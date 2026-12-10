#![no_std]
#![allow(unexpected_cfgs)]

use pinocchio::{
    account_info::AccountInfo,
    cpi::slice_invoke_signed,
    entrypoint,
    instruction::{AccountMeta, Instruction, Seed, Signer},
    program_error::ProgramError,
    pubkey::{find_program_address, Pubkey},
    sysvars::{clock::Clock, rent::Rent, Sysvar},
    ProgramResult,
};

entrypoint!(process_instruction);

#[cfg(target_os = "solana")]
#[panic_handler]
fn panic(_info: &core::panic::PanicInfo) -> ! {
    unsafe {
        pinocchio::syscalls::abort();
    }
}

/// Hard-capped maximum protocol fee (200 bps = 2.00%). Even authority cannot exceed this.
pub const MAX_FEE_BPS: u16 = 200;
/// 48-hour on-chain timelock for sensitive Config changes (fee hikes, treasury changes, new keepers).
pub const CONFIG_TIMELOCK_SECONDS: i64 = 48 * 3600;
/// Proposals expire 7 days after becoming executable so stale proposals can never act as a dormant switch.
pub const CONFIG_PROPOSAL_EXPIRY_SECONDS: i64 = 7 * 24 * 3600;
/// Maximum allowed active-bin slippage for keeper-initiated Meteora `add_liquidity_by_strategy` CPIs.
/// Sized to 100 bins so 4% slippage works cleanly even on narrow 5-25 bps Meteora pools
/// (`ceil(4 / (binStep / 100))` = 20 bins @ 20 bps, 40 bins @ 10 bps, 80 bins @ 5 bps).
pub const MAX_KEEPER_ADD_LIQ_SLIPPAGE_BINS: i32 = 100;

/// Account discriminators (zero-copy, fixed 8 bytes)
pub const CFG_DISC: [u8; 8] = *b"ZAPCFG01";
pub const PEND_DISC: [u8; 8] = *b"ZAPPND01";
pub const POS_DISC: [u8; 8] = *b"ZAPPOS01";

/// Config PDA layout (176 bytes):
/// [0..8]:   disc ("ZAPCFG01")
/// [8..40]:  authority
/// [40..72]: keeper_0 (@zaplp)
/// [72..104]: keeper_1 (@uponlylp)
/// [104..136]: keeper_2 (@wicklp)
/// [136..168]: treasury
/// [168..170]: fee_bps (u16 LE, <= 200)
/// [170]:      bump (u8)
/// [171..175]: config_nonce (u32 LE, incremented on every Config mutation to invalidate stale proposals)
/// [175]:      reserved
pub const CFG_SIZE: usize = 176;

/// PendingConfig PDA layout (184 bytes, seeds = ["cfg_pending"]):
/// [0..8]:     disc ("ZAPPND01")
/// [8..40]:    new_authority
/// [40..72]:   keeper_0
/// [72..104]:  keeper_1
/// [104..136]: keeper_2
/// [136..168]: treasury
/// [168..170]: fee_bps (u16 LE, <= 200)
/// [170]:      bump (u8)
/// [171..175]: expected_config_nonce (u32 LE snapshot from config_pda at propose time)
/// [175]:      reserved
/// [176..184]: executable_after_ts (i64 LE)
pub const PEND_CFG_SIZE: usize = 184;

/// PositionVault PDA layout (144 bytes):
/// [0..8]:   disc ("ZAPPOS01")
/// [8..40]:  owner (immutable user wallet)
/// [40..72]: position (Meteora PositionV2 pubkey)
/// [72..104]: lb_pair (Meteora LbPair pubkey)
/// [104..136]: token_mint
/// [136]:    strategy (0=BALANCED, 1=UPONLY, 2=WICK, 3=MM)
/// [137]:    bump
/// [138]:    status (1=OPEN, 2=CLOSED)
/// [139]:    owner_locked (0=unlocked, 1=owner-only sovereign lock; blocks all keepers!)
/// [140..144]: reserved
pub const POS_SIZE: usize = 144;

pub const STATUS_OPEN: u8 = 1;
pub const STATUS_CLOSED: u8 = 2;
pub const ZERO_PUBKEY: Pubkey = [0u8; 32];

/// Well-known Solana Program IDs (raw 32-byte pubkeys for zero base58 runtime bloat)
pub const SYSTEM_PROGRAM_ID: Pubkey = [0u8; 32];

/// SPL Token Program: TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA
pub const TOKEN_PROGRAM_ID: Pubkey = [
    6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172, 28, 180, 133,
    237, 95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169,
];

/// SPL Token-2022 Program: TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb
pub const TOKEN_2022_PROGRAM_ID: Pubkey = [
    6, 221, 246, 225, 238, 117, 143, 222, 24, 66, 93, 188, 228, 108, 205, 218, 182, 26, 252, 77,
    131, 185, 13, 39, 254, 189, 249, 40, 216, 161, 139, 252,
];

/// Meteora DLMM Program: LBUZKhRxPF3XUpBCjp4YzTKgLccjZhTSDM9YuVaPwxo
pub const METEORA_DLMM_PROGRAM_ID: Pubkey = [
    4, 233, 225, 47, 188, 132, 232, 38, 201, 50, 204, 233, 226, 100, 12, 206, 21, 89, 12, 28, 98,
    115, 176, 146, 87, 8, 186, 59, 133, 32, 176, 188,
];

/// Whitelisted Meteora DLMM 8-byte Anchor discriminators (verified from @meteora-ag/dlmm IDL)
const DISC_INIT_POSITION: [u8; 8] = [219, 192, 234, 71, 190, 191, 102, 80];
const DISC_INIT_POSITION_PDA: [u8; 8] = [46, 82, 125, 146, 85, 141, 228, 153];
const DISC_ADD_LIQ_V1: [u8; 8] = [7, 3, 150, 127, 148, 40, 61, 200];
const DISC_ADD_LIQ_V2: [u8; 8] = [3, 221, 149, 218, 111, 141, 118, 213];
const DISC_CLAIM_FEE_V1: [u8; 8] = [169, 32, 79, 137, 136, 232, 70, 137];
const DISC_CLAIM_FEE_V2: [u8; 8] = [112, 191, 101, 171, 28, 144, 127, 187];
const DISC_CLAIM_REWARD_V1: [u8; 8] = [149, 95, 181, 242, 94, 90, 158, 162];
const DISC_CLAIM_REWARD_V2: [u8; 8] = [190, 3, 127, 119, 178, 87, 157, 183];
const DISC_REMOVE_RANGE_V1: [u8; 8] = [26, 82, 102, 152, 240, 74, 105, 26];
const DISC_REMOVE_RANGE_V2: [u8; 8] = [204, 2, 195, 145, 53, 145, 145, 205];
const DISC_REMOVE_ALL: [u8; 8] = [10, 51, 61, 35, 112, 105, 24, 85];
const DISC_CLOSE_POS_V1: [u8; 8] = [123, 134, 81, 0, 49, 68, 98, 98];
const DISC_CLOSE_POS_V2: [u8; 8] = [174, 90, 35, 115, 186, 40, 147, 226];
const DISC_CLOSE_IF_EMPTY: [u8; 8] = [59, 124, 212, 118, 91, 152, 110, 157];

const MAX_CPI_ACCOUNTS: usize = 32;
const MAX_SWEEP_ACCOUNTS: usize = 16;

/// Instruction router:
/// - `0`: InitConfig { fee_bps: u16 }
/// - `1`: UpdateConfig { fee_bps: u16 } (instant ONLY for safe ops: lowering fee, revoking keepers, or signed authority transfer)
/// - `2`: InitPositionVault { strategy: u8, owner, position, lb_pair, token_mint }
/// - `3`: MeteoraCpi { raw_meteora_ix_data }
/// - `4`: SettleSolToOwner { close_vault: u8 }
/// - `5`: SweepTokenToOwner { amount: u64, decimals: u8 }
/// - `6`: CloseVaultTokenAccount (unwraps WSOL or reclaims empty vault ATA rent strictly to vault_pda or vault.owner)
/// - `7`: SetVaultLock { locked: u8 } (owner-only sovereign switch to lock out all keepers immediately)
/// - `8`: ProposeConfigUpdate { fee_bps: u16 } (queues fee hike / treasury change / new keeper behind 48h timelock)
/// - `9`: ExecuteConfigUpdate (applies queued config change after 48h timelock elapses)
/// - `10`: CancelConfigUpdate (instantly cancels pending config update & refunds rent to authority)
pub fn process_instruction(
    program_id: &Pubkey,
    accounts: &[AccountInfo],
    data: &[u8],
) -> ProgramResult {
    let (&tag, rest) = data.split_first().ok_or(ProgramError::InvalidInstructionData)?;
    match tag {
        0 => ix_init_config(program_id, accounts, rest),
        1 => ix_update_config(program_id, accounts, rest),
        2 => ix_init_position_vault(program_id, accounts, rest),
        3 => ix_meteora_cpi(program_id, accounts, rest),
        4 => ix_settle_sol_to_owner(program_id, accounts, rest),
        5 => ix_sweep_token_to_owner(program_id, accounts, rest),
        6 => ix_close_vault_token_account(program_id, accounts),
        7 => ix_set_vault_lock(program_id, accounts, rest),
        8 => ix_propose_config_update(program_id, accounts, rest),
        9 => ix_execute_config_update(program_id, accounts),
        10 => ix_cancel_config_update(program_id, accounts),
        _ => Err(ProgramError::InvalidInstructionData),
    }
}

#[inline(always)]
fn read_pubkey(slice: &[u8], offset: usize) -> Pubkey {
    let mut out = [0u8; 32];
    out.copy_from_slice(&slice[offset..offset + 32]);
    out
}

#[inline(always)]
fn read_u16(slice: &[u8], offset: usize) -> u16 {
    u16::from_le_bytes([slice[offset], slice[offset + 1]])
}

#[inline(always)]
fn read_u32(slice: &[u8], offset: usize) -> u32 {
    u32::from_le_bytes([
        slice[offset],
        slice[offset + 1],
        slice[offset + 2],
        slice[offset + 3],
    ])
}

#[inline(always)]
fn read_i32(slice: &[u8], offset: usize) -> i32 {
    i32::from_le_bytes([
        slice[offset],
        slice[offset + 1],
        slice[offset + 2],
        slice[offset + 3],
    ])
}

#[inline(always)]
fn read_i64(slice: &[u8], offset: usize) -> i64 {
    let mut b = [0u8; 8];
    b.copy_from_slice(&slice[offset..offset + 8]);
    i64::from_le_bytes(b)
}

#[inline(always)]
fn read_u64(slice: &[u8], offset: usize) -> u64 {
    let mut b = [0u8; 8];
    b.copy_from_slice(&slice[offset..offset + 8]);
    u64::from_le_bytes(b)
}

#[inline(always)]
fn is_token_program(key: &Pubkey) -> bool {
    key == &TOKEN_PROGRAM_ID || key == &TOKEN_2022_PROGRAM_ID
}

fn is_authorized_keeper(cfg_data: &[u8], caller: &Pubkey) -> bool {
    if caller == &ZERO_PUBKEY {
        return false;
    }
    let c = caller.as_slice();
    &cfg_data[40..72] == c || &cfg_data[72..104] == c || &cfg_data[104..136] == c
}

fn assert_caller_allowed(
    cfg_data: &[u8],
    caller: &Pubkey,
    owner: &Pubkey,
    owner_locked: bool,
) -> ProgramResult {
    if caller == owner {
        return Ok(());
    }
    if owner_locked {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if !is_authorized_keeper(cfg_data, caller) {
        return Err(ProgramError::MissingRequiredSignature);
    }
    Ok(())
}

fn assert_token_account_owner(
    acc: &AccountInfo,
    allowed_a: &Pubkey,
    allowed_b: &Pubkey,
) -> ProgramResult {
    if !acc.is_owned_by(&TOKEN_PROGRAM_ID) && !acc.is_owned_by(&TOKEN_2022_PROGRAM_ID) {
        return Err(ProgramError::IllegalOwner);
    }
    let data = acc.try_borrow_data()?;
    if data.len() < 165 {
        return Err(ProgramError::InvalidAccountData);
    }
    let tok_owner = &data[32..64];
    if tok_owner != allowed_a.as_slice() && tok_owner != allowed_b.as_slice() {
        return Err(ProgramError::IllegalOwner);
    }
    Ok(())
}

fn assert_config_pda(program_id: &Pubkey, config_pda: &AccountInfo) -> ProgramResult {
    if !config_pda.is_owned_by(program_id) {
        return Err(ProgramError::IllegalOwner);
    }
    let (expected_cfg, _) = find_program_address(&[b"cfg"], program_id);
    if config_pda.key() != &expected_cfg {
        return Err(ProgramError::InvalidSeeds);
    }
    Ok(())
}

/// Pre-funded PDA-safe account initializer:
/// - If `pda.lamports() == 0`, uses standard `SystemProgram::CreateAccount`.
/// - If someone pre-funded `pda` with dust lamports (1-lamport griefing DoS), tops up any rent
///   shortfall via `Transfer`, then runs `Allocate` + `Assign` signed by the PDA.
fn create_pda_account(
    payer: &AccountInfo,
    pda: &AccountInfo,
    system_program: &AccountInfo,
    space: usize,
    program_id: &Pubkey,
    signers: &[Signer],
) -> ProgramResult {
    if system_program.key() != &SYSTEM_PROGRAM_ID {
        return Err(ProgramError::IncorrectProgramId);
    }
    let required_lamports = Rent::get()?.minimum_balance(space);
    let current_lamports = pda.lamports();

    if current_lamports == 0 {
        let mut ix_data = [0u8; 52];
        ix_data[4..12].copy_from_slice(&required_lamports.to_le_bytes());
        ix_data[12..20].copy_from_slice(&(space as u64).to_le_bytes());
        ix_data[20..52].copy_from_slice(program_id);

        let metas = [
            AccountMeta::writable_signer(payer.key()),
            AccountMeta::writable_signer(pda.key()),
        ];
        let ix = Instruction {
            program_id: &SYSTEM_PROGRAM_ID,
            accounts: &metas,
            data: &ix_data,
        };
        return slice_invoke_signed(&ix, &[payer, pda], signers);
    }

    if pda.data_len() > 0 || !pda.is_owned_by(&SYSTEM_PROGRAM_ID) {
        return Err(ProgramError::AccountAlreadyInitialized);
    }

    // 1. Top up rent shortfall if pre-funded below rent-exempt minimum
    if current_lamports < required_lamports {
        let shortfall = required_lamports.saturating_sub(current_lamports);
        let mut transfer_data = [0u8; 12];
        transfer_data[0..4].copy_from_slice(&2u32.to_le_bytes()); // SystemInstruction::Transfer
        transfer_data[4..12].copy_from_slice(&shortfall.to_le_bytes());
        let transfer_metas = [
            AccountMeta::writable_signer(payer.key()),
            AccountMeta::writable(pda.key()),
        ];
        let transfer_ix = Instruction {
            program_id: &SYSTEM_PROGRAM_ID,
            accounts: &transfer_metas,
            data: &transfer_data,
        };
        slice_invoke_signed(&transfer_ix, &[payer, pda], &[])?;
    }

    // 2. Allocate space on the pre-funded PDA
    let mut alloc_data = [0u8; 12];
    alloc_data[0..4].copy_from_slice(&8u32.to_le_bytes()); // SystemInstruction::Allocate
    alloc_data[4..12].copy_from_slice(&(space as u64).to_le_bytes());
    let alloc_metas = [AccountMeta::writable_signer(pda.key())];
    let alloc_ix = Instruction {
        program_id: &SYSTEM_PROGRAM_ID,
        accounts: &alloc_metas,
        data: &alloc_data,
    };
    slice_invoke_signed(&alloc_ix, &[pda], signers)?;

    // 3. Assign ownership to `program_id`
    let mut assign_data = [0u8; 36];
    assign_data[0..4].copy_from_slice(&1u32.to_le_bytes()); // SystemInstruction::Assign
    assign_data[4..36].copy_from_slice(program_id);
    let assign_metas = [AccountMeta::writable_signer(pda.key())];
    let assign_ix = Instruction {
        program_id: &SYSTEM_PROGRAM_ID,
        accounts: &assign_metas,
        data: &assign_data,
    };
    slice_invoke_signed(&assign_ix, &[pda], signers)
}

/// Ix 0: InitConfig
/// Accounts: [0: authority (S,W), 1: config_pda (W), 2: keeper_0, 3: keeper_1, 4: keeper_2, 5: treasury, 6: system_program]
fn ix_init_config(program_id: &Pubkey, accounts: &[AccountInfo], rest: &[u8]) -> ProgramResult {
    if accounts.len() < 7 || rest.len() < 2 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let authority = &accounts[0];
    let config_pda = &accounts[1];
    let keeper_0 = &accounts[2];
    let keeper_1 = &accounts[3];
    let keeper_2 = &accounts[4];
    let treasury = &accounts[5];
    let system_program = &accounts[6];

    if !authority.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let fee_bps = read_u16(rest, 0);
    if fee_bps > MAX_FEE_BPS {
        return Err(ProgramError::InvalidArgument);
    }

    let (expected_pda, bump) = find_program_address(&[b"cfg"], program_id);
    if config_pda.key() != &expected_pda {
        return Err(ProgramError::InvalidSeeds);
    }
    if config_pda.lamports() > 0 && config_pda.data_len() > 0 {
        return Err(ProgramError::AccountAlreadyInitialized);
    }

    let bump_slice = [bump];
    let seeds = [Seed::from(b"cfg"), Seed::from(&bump_slice)];
    let signer = [Signer::from(&seeds)];
    create_pda_account(authority, config_pda, system_program, CFG_SIZE, program_id, &signer)?;

    let mut d = config_pda.try_borrow_mut_data()?;
    d[0..8].copy_from_slice(&CFG_DISC);
    d[8..40].copy_from_slice(authority.key());
    d[40..72].copy_from_slice(keeper_0.key());
    d[72..104].copy_from_slice(keeper_1.key());
    d[104..136].copy_from_slice(keeper_2.key());
    d[136..168].copy_from_slice(treasury.key());
    d[168..170].copy_from_slice(&fee_bps.to_le_bytes());
    d[170] = bump;
    Ok(())
}

/// Ix 1: UpdateConfig (INSTANT SAFE-ONLY PATH)
/// Only allows strictly defensive/non-escalating changes with 0s delay:
/// - Keeping or lowering `fee_bps` (increases require 48h timelock via Ix 8 + Ix 9)
/// - Keeping `treasury` unchanged (changes require 48h timelock)
/// - Keeping existing keepers or revoking a keeper to `[0;32]` (adding new keepers requires 48h timelock)
/// - Rotating `authority` ONLY if `new_authority` co-signs
/// Accounts: [0: authority (S), 1: config_pda (W), 2: keeper_0, 3: keeper_1, 4: keeper_2, 5: treasury, 6: new_authority]
fn ix_update_config(program_id: &Pubkey, accounts: &[AccountInfo], rest: &[u8]) -> ProgramResult {
    if accounts.len() < 7 || rest.len() < 2 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let authority = &accounts[0];
    let config_pda = &accounts[1];

    if !authority.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    assert_config_pda(program_id, config_pda)?;
    // Pre-immutability hardening: require new_authority to co-sign whenever rotating authority
    // away from the current authority (prevents accidental fat-finger permanent lockout).
    let new_authority = &accounts[6];
    if new_authority.key() != authority.key() && !new_authority.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let fee_bps = read_u16(rest, 0);
    if fee_bps > MAX_FEE_BPS {
        return Err(ProgramError::InvalidArgument);
    }

    let mut d = config_pda.try_borrow_mut_data()?;
    if d.len() < CFG_SIZE || d[0..8] != CFG_DISC {
        return Err(ProgramError::InvalidAccountData);
    }
    if &d[8..40] != authority.key().as_slice() {
        return Err(ProgramError::MissingRequiredSignature);
    }

    // Enforce 48h timelock for any sensitive escalation:
    // 1. Cannot increase fee_bps instantaneously
    let old_fee_bps = read_u16(&d, 168);
    if fee_bps > old_fee_bps {
        return Err(ProgramError::InvalidArgument);
    }
    // 2. Cannot change treasury instantaneously
    if accounts[5].key().as_slice() != &d[136..168] {
        return Err(ProgramError::InvalidArgument);
    }
    // 3. Each keeper slot must either be ZERO_PUBKEY (revocation) or already authorized
    for k in [accounts[2].key(), accounts[3].key(), accounts[4].key()] {
        if k != &ZERO_PUBKEY && !is_authorized_keeper(&d, k) {
            return Err(ProgramError::InvalidArgument);
        }
    }

    d[8..40].copy_from_slice(accounts[6].key());
    d[40..72].copy_from_slice(accounts[2].key());
    d[72..104].copy_from_slice(accounts[3].key());
    d[104..136].copy_from_slice(accounts[4].key());
    d[136..168].copy_from_slice(accounts[5].key());
    d[168..170].copy_from_slice(&fee_bps.to_le_bytes());
    // Bump config_nonce so any pending timelock proposal created before this emergency update is auto-invalidated (M-1 FIX)
    let next_nonce = read_u32(&d, 171).wrapping_add(1);
    d[171..175].copy_from_slice(&next_nonce.to_le_bytes());
    Ok(())
}

/// Ix 2: InitPositionVault
/// Accounts: [0: signer_payer (S,W), 1: config_pda, 2: vault_pda (W), 3: system_program]
fn ix_init_position_vault(
    program_id: &Pubkey,
    accounts: &[AccountInfo],
    rest: &[u8],
) -> ProgramResult {
    if accounts.len() < 4 || rest.len() < 129 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let payer = &accounts[0];
    let config_pda = &accounts[1];
    let vault_pda = &accounts[2];
    let system_program = &accounts[3];

    if !payer.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    assert_config_pda(program_id, config_pda)?;

    let strategy = rest[0];
    let owner = read_pubkey(rest, 1);
    let position = read_pubkey(rest, 33);
    let lb_pair = read_pubkey(rest, 65);
    let token_mint = read_pubkey(rest, 97);

    if owner == ZERO_PUBKEY
        || position == ZERO_PUBKEY
        || lb_pair == ZERO_PUBKEY
        || token_mint == ZERO_PUBKEY
    {
        return Err(ProgramError::InvalidArgument);
    }

    {
        let cfg = config_pda.try_borrow_data()?;
        if cfg.len() < CFG_SIZE || cfg[0..8] != CFG_DISC {
            return Err(ProgramError::InvalidAccountData);
        }
        if !is_authorized_keeper(&cfg, payer.key()) && payer.key() != &owner {
            return Err(ProgramError::MissingRequiredSignature);
        }
    }

    let (expected_vault, bump) =
        find_program_address(&[b"pos", owner.as_slice(), position.as_slice()], program_id);
    if vault_pda.key() != &expected_vault {
        return Err(ProgramError::InvalidSeeds);
    }
    if vault_pda.lamports() > 0 && vault_pda.data_len() > 0 {
        return Err(ProgramError::AccountAlreadyInitialized);
    }

    let bump_slice = [bump];
    let seeds = [
        Seed::from(b"pos"),
        Seed::from(owner.as_slice()),
        Seed::from(position.as_slice()),
        Seed::from(&bump_slice),
    ];
    let signer = [Signer::from(&seeds)];
    create_pda_account(payer, vault_pda, system_program, POS_SIZE, program_id, &signer)?;

    let mut vd = vault_pda.try_borrow_mut_data()?;
    vd[0..8].copy_from_slice(&POS_DISC);
    vd[8..40].copy_from_slice(&owner);
    vd[40..72].copy_from_slice(&position);
    vd[72..104].copy_from_slice(&lb_pair);
    vd[104..136].copy_from_slice(&token_mint);
    vd[136] = strategy;
    vd[137] = bump;
    vd[138] = STATUS_OPEN;
    Ok(())
}

/// Ix 3: MeteoraCpi — Strictly whitelisted Meteora DLMM CPI signed by `vault_pda`.
fn ix_meteora_cpi(program_id: &Pubkey, accounts: &[AccountInfo], meteora_data: &[u8]) -> ProgramResult {
    if accounts.len() < 6 || meteora_data.len() < 8 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let caller = &accounts[0];
    let config_pda = &accounts[1];
    let vault_pda = &accounts[2];
    let meteora_prog = &accounts[3];
    let cpi_accs = &accounts[4..];

    if !caller.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if meteora_prog.key() != &METEORA_DLMM_PROGRAM_ID {
        return Err(ProgramError::IncorrectProgramId);
    }
    assert_config_pda(program_id, config_pda)?;
    if !vault_pda.is_owned_by(program_id) {
        return Err(ProgramError::IllegalOwner);
    }
    if cpi_accs.len() > MAX_CPI_ACCOUNTS {
        return Err(ProgramError::InvalidInstructionData);
    }

    let (owner, position, lb_pair, token_mint, bump, owner_locked) = {
        let vd = vault_pda.try_borrow_data()?;
        if vd.len() < POS_SIZE || vd[0..8] != POS_DISC {
            return Err(ProgramError::InvalidAccountData);
        }
        (
            read_pubkey(&vd, 8),
            read_pubkey(&vd, 40),
            read_pubkey(&vd, 72),
            read_pubkey(&vd, 104),
            vd[137],
            vd[139] == 1,
        )
    };

    let is_owner = caller.key() == &owner;
    {
        let cfg = config_pda.try_borrow_data()?;
        if cfg.len() < CFG_SIZE || cfg[0..8] != CFG_DISC {
            return Err(ProgramError::InvalidAccountData);
        }
        assert_caller_allowed(&cfg, caller.key(), &owner, owner_locked)?;
    }

    let mut disc = [0u8; 8];
    disc.copy_from_slice(&meteora_data[0..8]);
    let vault_key = vault_pda.key();
    let mut marks_closed = false;

    match disc {
        DISC_INIT_POSITION => {
            if cpi_accs.len() < 4
                || cpi_accs[1].key() != &position
                || cpi_accs[2].key() != &lb_pair
                || cpi_accs[3].key() != vault_key
            {
                return Err(ProgramError::InvalidAccountData);
            }
        }
        DISC_INIT_POSITION_PDA => {
            if cpi_accs.len() < 5
                || cpi_accs[2].key() != &position
                || cpi_accs[3].key() != &lb_pair
                || cpi_accs[4].key() != vault_key
            {
                return Err(ProgramError::InvalidAccountData);
            }
        }
        DISC_ADD_LIQ_V1 => {
            if cpi_accs.len() < 12
                || cpi_accs[0].key() != &position
                || cpi_accs[1].key() != &lb_pair
                || cpi_accs[11].key() != vault_key
                || (cpi_accs[7].key() != &token_mint && cpi_accs[8].key() != &token_mint)
            {
                return Err(ProgramError::InvalidAccountData);
            }
            if !is_owner {
                if meteora_data.len() < 40 {
                    return Err(ProgramError::InvalidInstructionData);
                }
                let max_slip = read_i32(meteora_data, 28);
                if max_slip < 0 || max_slip > MAX_KEEPER_ADD_LIQ_SLIPPAGE_BINS {
                    return Err(ProgramError::InvalidArgument);
                }
            }
        }
        DISC_ADD_LIQ_V2 => {
            if cpi_accs.len() < 10
                || cpi_accs[0].key() != &position
                || cpi_accs[1].key() != &lb_pair
                || cpi_accs[9].key() != vault_key
                || (cpi_accs[7].key() != &token_mint && cpi_accs[8].key() != &token_mint)
            {
                return Err(ProgramError::InvalidAccountData);
            }
            if !is_owner {
                if meteora_data.len() < 40 {
                    return Err(ProgramError::InvalidInstructionData);
                }
                let max_slip = read_i32(meteora_data, 28);
                if max_slip < 0 || max_slip > MAX_KEEPER_ADD_LIQ_SLIPPAGE_BINS {
                    return Err(ProgramError::InvalidArgument);
                }
            }
        }
        DISC_CLAIM_FEE_V1 => {
            if cpi_accs.len() < 11
                || cpi_accs[0].key() != &lb_pair
                || cpi_accs[1].key() != &position
                || cpi_accs[4].key() != vault_key
                || (cpi_accs[9].key() != &token_mint && cpi_accs[10].key() != &token_mint)
            {
                return Err(ProgramError::InvalidAccountData);
            }
            assert_token_account_owner(&cpi_accs[7], &owner, vault_key)?;
            assert_token_account_owner(&cpi_accs[8], &owner, vault_key)?;
        }
        DISC_CLAIM_FEE_V2 => {
            if cpi_accs.len() < 9
                || cpi_accs[0].key() != &lb_pair
                || cpi_accs[1].key() != &position
                || cpi_accs[2].key() != vault_key
                || (cpi_accs[7].key() != &token_mint && cpi_accs[8].key() != &token_mint)
            {
                return Err(ProgramError::InvalidAccountData);
            }
            assert_token_account_owner(&cpi_accs[5], &owner, vault_key)?;
            assert_token_account_owner(&cpi_accs[6], &owner, vault_key)?;
        }
        DISC_CLAIM_REWARD_V1 => {
            if cpi_accs.len() < 9
                || cpi_accs[0].key() != &lb_pair
                || cpi_accs[1].key() != &position
                || cpi_accs[4].key() != vault_key
            {
                return Err(ProgramError::InvalidAccountData);
            }
            assert_token_account_owner(&cpi_accs[7], &owner, vault_key)?;
        }
        DISC_CLAIM_REWARD_V2 => {
            if cpi_accs.len() < 7
                || cpi_accs[0].key() != &lb_pair
                || cpi_accs[1].key() != &position
                || cpi_accs[2].key() != vault_key
            {
                return Err(ProgramError::InvalidAccountData);
            }
            assert_token_account_owner(&cpi_accs[5], &owner, vault_key)?;
        }
        DISC_REMOVE_RANGE_V1 | DISC_REMOVE_ALL => {
            if cpi_accs.len() < 12
                || cpi_accs[0].key() != &position
                || cpi_accs[1].key() != &lb_pair
                || cpi_accs[11].key() != vault_key
                || (cpi_accs[7].key() != &token_mint && cpi_accs[8].key() != &token_mint)
            {
                return Err(ProgramError::InvalidAccountData);
            }
            assert_token_account_owner(&cpi_accs[3], &owner, vault_key)?;
            assert_token_account_owner(&cpi_accs[4], &owner, vault_key)?;
        }
        DISC_REMOVE_RANGE_V2 => {
            if cpi_accs.len() < 10
                || cpi_accs[0].key() != &position
                || cpi_accs[1].key() != &lb_pair
                || cpi_accs[9].key() != vault_key
                || (cpi_accs[7].key() != &token_mint && cpi_accs[8].key() != &token_mint)
            {
                return Err(ProgramError::InvalidAccountData);
            }
            assert_token_account_owner(&cpi_accs[3], &owner, vault_key)?;
            assert_token_account_owner(&cpi_accs[4], &owner, vault_key)?;
        }
        DISC_CLOSE_POS_V1 => {
            if cpi_accs.len() < 6
                || cpi_accs[0].key() != &position
                || cpi_accs[1].key() != &lb_pair
                || cpi_accs[4].key() != vault_key
            {
                return Err(ProgramError::InvalidAccountData);
            }
            let rr = cpi_accs[5].key();
            if rr != &owner && rr != vault_key {
                return Err(ProgramError::IllegalOwner);
            }
            marks_closed = true;
        }
        DISC_CLOSE_POS_V2 | DISC_CLOSE_IF_EMPTY => {
            if cpi_accs.len() < 3
                || cpi_accs[0].key() != &position
                || cpi_accs[1].key() != vault_key
            {
                return Err(ProgramError::InvalidAccountData);
            }
            let rr = cpi_accs[2].key();
            if rr != &owner && rr != vault_key {
                return Err(ProgramError::IllegalOwner);
            }
            marks_closed = true;
        }
        _ => return Err(ProgramError::InvalidInstructionData),
    }

    let n = cpi_accs.len();
    let metas: [AccountMeta; MAX_CPI_ACCOUNTS] = core::array::from_fn(|i| {
        if i < n {
            let a = &cpi_accs[i];
            AccountMeta {
                pubkey: a.key(),
                is_writable: a.is_writable(),
                is_signer: a.is_signer() || a.key() == vault_key,
            }
        } else {
            AccountMeta::readonly(vault_key)
        }
    });
    let info_refs: [&AccountInfo; MAX_CPI_ACCOUNTS] = core::array::from_fn(|i| {
        if i < n {
            &cpi_accs[i]
        } else {
            vault_pda
        }
    });

    let ix = Instruction {
        program_id: &METEORA_DLMM_PROGRAM_ID,
        accounts: &metas[..n],
        data: meteora_data,
    };

    let bump_slice = [bump];
    let seeds = [
        Seed::from(b"pos"),
        Seed::from(owner.as_slice()),
        Seed::from(position.as_slice()),
        Seed::from(&bump_slice),
    ];
    let signer = [Signer::from(&seeds)];
    slice_invoke_signed(&ix, &info_refs[..n], &signer)?;

    // Pre-immutability hardening: only mark STATUS_CLOSED when Meteora actually closed PositionV2
    // (lamports == 0). Prevents `close_position_if_empty` no-op on a non-empty position from
    // prematurely unlocking `SettleSolToOwner(close_vault=1)`.
    if marks_closed && cpi_accs[0].lamports() == 0 {
        let mut vd = vault_pda.try_borrow_mut_data()?;
        vd[138] = STATUS_CLOSED;
    }

    Ok(())
}

/// Ix 4: SettleSolToOwner
fn ix_settle_sol_to_owner(
    program_id: &Pubkey,
    accounts: &[AccountInfo],
    rest: &[u8],
) -> ProgramResult {
    if accounts.len() < 5 || rest.is_empty() {
        return Err(ProgramError::InvalidInstructionData);
    }
    let caller = &accounts[0];
    let config_pda = &accounts[1];
    let vault_pda = &accounts[2];
    let owner_dest = &accounts[3];
    let treasury_dest = &accounts[4];
    let close_vault = rest[0] == 1;

    if !caller.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    assert_config_pda(program_id, config_pda)?;
    if !vault_pda.is_owned_by(program_id) {
        return Err(ProgramError::IllegalOwner);
    }

    let (owner, stored_position, status, owner_locked) = {
        let vd = vault_pda.try_borrow_data()?;
        if vd.len() < POS_SIZE || vd[0..8] != POS_DISC {
            return Err(ProgramError::InvalidAccountData);
        }
        (read_pubkey(&vd, 8), read_pubkey(&vd, 40), vd[138], vd[139] == 1)
    };

    let is_owner = caller.key() == &owner;
    let (treasury, fee_bps) = {
        let cfg = config_pda.try_borrow_data()?;
        if cfg.len() < CFG_SIZE || cfg[0..8] != CFG_DISC {
            return Err(ProgramError::InvalidAccountData);
        }
        assert_caller_allowed(&cfg, caller.key(), &owner, owner_locked)?;
        (read_pubkey(&cfg, 136), read_u16(&cfg, 168))
    };

    if owner_dest.key() != &owner || treasury_dest.key() != &treasury {
        return Err(ProgramError::IllegalOwner);
    }

    let total_lamports = vault_pda.lamports();
    let min_rent = Rent::get()?.minimum_balance(POS_SIZE);
    // Allow closing abandoned vaults whose PositionV2 was never initialized (or already zeroed)
    // when the caller optionally passes `accounts[5] == stored_position` with 0 lamports & 0 bytes.
    let position_absent = accounts.len() >= 6
        && accounts[5].key() == &stored_position
        && accounts[5].lamports() == 0
        && accounts[5].data_len() == 0;
    let can_close = close_vault && (status == STATUS_CLOSED || position_absent);

    let distributable = if can_close {
        total_lamports
    } else {
        total_lamports.saturating_sub(min_rent)
    };
    if distributable == 0 {
        return Ok(());
    }

    let fee_basis = if can_close {
        distributable.saturating_sub(min_rent)
    } else {
        distributable
    };
    let fee_lamports = if is_owner || fee_bps == 0 {
        0u64
    } else {
        ((fee_basis as u128 * fee_bps.min(MAX_FEE_BPS) as u128) / 10_000u128) as u64
    };
    let owner_lamports = distributable.saturating_sub(fee_lamports);

    *vault_pda.try_borrow_mut_lamports()? = total_lamports.saturating_sub(distributable);
    *owner_dest.try_borrow_mut_lamports()? = owner_dest
        .lamports()
        .checked_add(owner_lamports)
        .ok_or(ProgramError::ArithmeticOverflow)?;
    if fee_lamports > 0 {
        *treasury_dest.try_borrow_mut_lamports()? = treasury_dest
            .lamports()
            .checked_add(fee_lamports)
            .ok_or(ProgramError::ArithmeticOverflow)?;
    }

    if can_close {
        let mut vd = vault_pda.try_borrow_mut_data()?;
        vd.fill(0);
    }

    Ok(())
}

/// Ix 5: SweepTokenToOwner — Transfers SPL/Token-2022 tokens strictly from `vault_ata` to `owner_ata`.
fn ix_sweep_token_to_owner(
    program_id: &Pubkey,
    accounts: &[AccountInfo],
    rest: &[u8],
) -> ProgramResult {
    if accounts.len() < 7 || rest.len() < 9 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let caller = &accounts[0];
    let config_pda = &accounts[1];
    let vault_pda = &accounts[2];
    let vault_ata = &accounts[3];
    let owner_ata = &accounts[4];
    let token_mint = &accounts[5];
    let token_program = &accounts[6];

    if !caller.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    assert_config_pda(program_id, config_pda)?;
    if !vault_pda.is_owned_by(program_id) {
        return Err(ProgramError::IllegalOwner);
    }
    if !is_token_program(token_program.key()) {
        return Err(ProgramError::IncorrectProgramId);
    }
    let extra_accs = &accounts[7..];
    let total_sweep_accs = 4 + extra_accs.len();
    if total_sweep_accs > MAX_SWEEP_ACCOUNTS {
        return Err(ProgramError::InvalidInstructionData);
    }

    let (owner, position, bump, owner_locked) = {
        let vd = vault_pda.try_borrow_data()?;
        if vd.len() < POS_SIZE || vd[0..8] != POS_DISC {
            return Err(ProgramError::InvalidAccountData);
        }
        (read_pubkey(&vd, 8), read_pubkey(&vd, 40), vd[137], vd[139] == 1)
    };
    {
        let cfg = config_pda.try_borrow_data()?;
        if cfg.len() < CFG_SIZE || cfg[0..8] != CFG_DISC {
            return Err(ProgramError::InvalidAccountData);
        }
        assert_caller_allowed(&cfg, caller.key(), &owner, owner_locked)?;
    }

    assert_token_account_owner(vault_ata, vault_pda.key(), vault_pda.key())?;
    assert_token_account_owner(owner_ata, &owner, &owner)?;

    let mut amount = read_u64(rest, 0);
    let decimals = rest[8];
    if amount == 0 {
        let ata_data = vault_ata.try_borrow_data()?;
        amount = read_u64(&ata_data, 64);
    }
    if amount == 0 {
        return Ok(());
    }

    let mut ix_data = [0u8; 10];
    ix_data[0] = 12; // TransferChecked
    ix_data[1..9].copy_from_slice(&amount.to_le_bytes());
    ix_data[9] = decimals;

    // Forward any remaining accounts (accounts[7..]) for Token-2022 transfer-hook mints.
    let metas: [AccountMeta; MAX_SWEEP_ACCOUNTS] = core::array::from_fn(|i| match i {
        0 => AccountMeta::writable(vault_ata.key()),
        1 => AccountMeta::readonly(token_mint.key()),
        2 => AccountMeta::writable(owner_ata.key()),
        3 => AccountMeta::readonly_signer(vault_pda.key()),
        _ if i < total_sweep_accs => {
            let a = &extra_accs[i - 4];
            AccountMeta {
                pubkey: a.key(),
                is_writable: a.is_writable(),
                is_signer: a.is_signer(),
            }
        }
        _ => AccountMeta::readonly(vault_pda.key()),
    });
    let info_refs: [&AccountInfo; MAX_SWEEP_ACCOUNTS] = core::array::from_fn(|i| match i {
        0 => vault_ata,
        1 => token_mint,
        2 => owner_ata,
        3 => vault_pda,
        _ if i < total_sweep_accs => &extra_accs[i - 4],
        _ => vault_pda,
    });
    let ix = Instruction {
        program_id: token_program.key(),
        accounts: &metas[..total_sweep_accs],
        data: &ix_data,
    };
    let bump_slice = [bump];
    let seeds = [
        Seed::from(b"pos"),
        Seed::from(owner.as_slice()),
        Seed::from(position.as_slice()),
        Seed::from(&bump_slice),
    ];
    let signer = [Signer::from(&seeds)];
    slice_invoke_signed(&ix, &info_refs[..total_sweep_accs], &signer)
}

/// Ix 6: CloseVaultTokenAccount — Closes a vault-owned WSOL or empty token account,
/// strictly sending unwrapped lamports/rent ONLY to `vault_pda` or `vault.owner`.
/// Accounts: [0: caller (S), 1: config_pda, 2: vault_pda (W), 3: vault_ata (W), 4: lamport_dest (W), 5: token_program]
fn ix_close_vault_token_account(program_id: &Pubkey, accounts: &[AccountInfo]) -> ProgramResult {
    if accounts.len() < 6 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let caller = &accounts[0];
    let config_pda = &accounts[1];
    let vault_pda = &accounts[2];
    let vault_ata = &accounts[3];
    let lamport_dest = &accounts[4];
    let token_program = &accounts[5];

    if !caller.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    assert_config_pda(program_id, config_pda)?;
    if !vault_pda.is_owned_by(program_id) {
        return Err(ProgramError::IllegalOwner);
    }
    if !is_token_program(token_program.key()) {
        return Err(ProgramError::IncorrectProgramId);
    }

    let (owner, position, bump, owner_locked) = {
        let vd = vault_pda.try_borrow_data()?;
        if vd.len() < POS_SIZE || vd[0..8] != POS_DISC {
            return Err(ProgramError::InvalidAccountData);
        }
        (read_pubkey(&vd, 8), read_pubkey(&vd, 40), vd[137], vd[139] == 1)
    };
    {
        let cfg = config_pda.try_borrow_data()?;
        if cfg.len() < CFG_SIZE || cfg[0..8] != CFG_DISC {
            return Err(ProgramError::InvalidAccountData);
        }
        assert_caller_allowed(&cfg, caller.key(), &owner, owner_locked)?;
    }

    assert_token_account_owner(vault_ata, vault_pda.key(), vault_pda.key())?;
    if lamport_dest.key() != vault_pda.key() && lamport_dest.key() != &owner {
        return Err(ProgramError::IllegalOwner);
    }

    // SPL Token / Token-2022 CloseAccount (tag = 9)
    let ix_data = [9u8];
    let metas = [
        AccountMeta::writable(vault_ata.key()),
        AccountMeta::writable(lamport_dest.key()),
        AccountMeta::readonly_signer(vault_pda.key()),
    ];
    let ix = Instruction {
        program_id: token_program.key(),
        accounts: &metas,
        data: &ix_data,
    };
    let bump_slice = [bump];
    let seeds = [
        Seed::from(b"pos"),
        Seed::from(owner.as_slice()),
        Seed::from(position.as_slice()),
        Seed::from(&bump_slice),
    ];
    let signer = [Signer::from(&seeds)];
    slice_invoke_signed(&ix, &[vault_ata, lamport_dest, vault_pda], &signer)
}

/// Ix 7: SetVaultLock — Owner-only sovereign switch (`vd[139]`).
/// When locked (`1`), ALL keepers are immediately blocked from touching this vault; ONLY `owner`
/// can execute Meteora CPIs, sweeps, closes, or settlements (at 0% fee).
/// Accounts: [0: owner (S), 1: vault_pda (W)]
/// Data: [7, locked: u8 (0 or 1)]
fn ix_set_vault_lock(program_id: &Pubkey, accounts: &[AccountInfo], rest: &[u8]) -> ProgramResult {
    if accounts.len() < 2 || rest.is_empty() {
        return Err(ProgramError::InvalidInstructionData);
    }
    let owner_signer = &accounts[0];
    let vault_pda = &accounts[1];
    let locked = rest[0];
    if locked > 1 {
        return Err(ProgramError::InvalidArgument);
    }
    if !owner_signer.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if !vault_pda.is_owned_by(program_id) {
        return Err(ProgramError::IllegalOwner);
    }
    let mut vd = vault_pda.try_borrow_mut_data()?;
    if vd.len() < POS_SIZE || vd[0..8] != POS_DISC {
        return Err(ProgramError::InvalidAccountData);
    }
    if &vd[8..40] != owner_signer.key().as_slice() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    vd[139] = locked;
    Ok(())
}

/// Ix 8: ProposeConfigUpdate — Queues sensitive Config updates (fee hikes, treasury change, new keepers)
/// into the `["cfg_pending"]` PDA with a mandatory 48-hour on-chain timelock (`CONFIG_TIMELOCK_SECONDS`).
/// Accounts: [0: authority (S,W), 1: config_pda, 2: pending_pda (W), 3: keeper_0, 4: keeper_1, 5: keeper_2, 6: treasury, 7: new_authority, 8: system_program]
fn ix_propose_config_update(
    program_id: &Pubkey,
    accounts: &[AccountInfo],
    rest: &[u8],
) -> ProgramResult {
    if accounts.len() < 9 || rest.len() < 2 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let authority = &accounts[0];
    let config_pda = &accounts[1];
    let pending_pda = &accounts[2];
    let system_program = &accounts[8];

    if !authority.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    assert_config_pda(program_id, config_pda)?;

    let fee_bps = read_u16(rest, 0);
    if fee_bps > MAX_FEE_BPS {
        return Err(ProgramError::InvalidArgument);
    }
    if accounts[6].key() == &ZERO_PUBKEY || accounts[7].key() == &ZERO_PUBKEY {
        return Err(ProgramError::InvalidArgument);
    }

    let current_config_nonce = {
        let cfg = config_pda.try_borrow_data()?;
        if cfg.len() < CFG_SIZE || cfg[0..8] != CFG_DISC {
            return Err(ProgramError::InvalidAccountData);
        }
        if &cfg[8..40] != authority.key().as_slice() {
            return Err(ProgramError::MissingRequiredSignature);
        }
        read_u32(&cfg, 171)
    };

    let (expected_pending, bump) = find_program_address(&[b"cfg_pending"], program_id);
    if pending_pda.key() != &expected_pending {
        return Err(ProgramError::InvalidSeeds);
    }

    if !pending_pda.is_owned_by(program_id) {
        let bump_slice = [bump];
        let seeds = [Seed::from(b"cfg_pending"), Seed::from(&bump_slice)];
        let signer = [Signer::from(&seeds)];
        create_pda_account(authority, pending_pda, system_program, PEND_CFG_SIZE, program_id, &signer)?;
    } else if pending_pda.lamports() < Rent::get()?.minimum_balance(PEND_CFG_SIZE) {
        // L-1 FIX: Reject writing to a 0-lamport account closed earlier in the same transaction
        return Err(ProgramError::AccountNotRentExempt);
    }

    let now_ts = Clock::get()?.unix_timestamp;
    let exec_after = now_ts
        .checked_add(CONFIG_TIMELOCK_SECONDS)
        .ok_or(ProgramError::ArithmeticOverflow)?;

    let mut pd = pending_pda.try_borrow_mut_data()?;
    if pd.len() < PEND_CFG_SIZE {
        return Err(ProgramError::InvalidAccountData);
    }
    pd[0..8].copy_from_slice(&PEND_DISC);
    pd[8..40].copy_from_slice(accounts[7].key());
    pd[40..72].copy_from_slice(accounts[3].key());
    pd[72..104].copy_from_slice(accounts[4].key());
    pd[104..136].copy_from_slice(accounts[5].key());
    pd[136..168].copy_from_slice(accounts[6].key());
    pd[168..170].copy_from_slice(&fee_bps.to_le_bytes());
    pd[170] = bump;
    pd[171..175].copy_from_slice(&current_config_nonce.to_le_bytes());
    pd[176..184].copy_from_slice(&exec_after.to_le_bytes());
    Ok(())
}

/// Ix 9: ExecuteConfigUpdate — Executes a queued `["cfg_pending"]` update after the 48-hour timelock elapses.
/// Rejects stale proposals if `config_nonce` changed (M-1) or if >7 days elapsed past `exec_after` (M-2).
/// Accounts: [0: authority (S,W), 1: config_pda (W), 2: pending_pda (W), (optional) 3: new_authority (S if rotating)]
fn ix_execute_config_update(program_id: &Pubkey, accounts: &[AccountInfo]) -> ProgramResult {
    if accounts.len() < 3 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let authority = &accounts[0];
    let config_pda = &accounts[1];
    let pending_pda = &accounts[2];

    if !authority.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    assert_config_pda(program_id, config_pda)?;
    if !pending_pda.is_owned_by(program_id) {
        return Err(ProgramError::IllegalOwner);
    }
    let (expected_pending, _) = find_program_address(&[b"cfg_pending"], program_id);
    if pending_pda.key() != &expected_pending {
        return Err(ProgramError::InvalidSeeds);
    }

    let (new_auth, k0, k1, k2, new_treasury, new_fee_bps, expected_nonce, exec_after) = {
        let pd = pending_pda.try_borrow_data()?;
        if pd.len() < PEND_CFG_SIZE || pd[0..8] != PEND_DISC {
            return Err(ProgramError::InvalidAccountData);
        }
        (
            read_pubkey(&pd, 8),
            read_pubkey(&pd, 40),
            read_pubkey(&pd, 72),
            read_pubkey(&pd, 104),
            read_pubkey(&pd, 136),
            read_u16(&pd, 168),
            read_u32(&pd, 171),
            read_i64(&pd, 176),
        )
    };

    if new_fee_bps > MAX_FEE_BPS {
        return Err(ProgramError::InvalidArgument);
    }
    let now_ts = Clock::get()?.unix_timestamp;
    if now_ts < exec_after {
        return Err(ProgramError::InvalidArgument);
    }
    // M-2 FIX: Expire stale proposals 7 days after becoming executable
    if now_ts > exec_after.saturating_add(CONFIG_PROPOSAL_EXPIRY_SECONDS) {
        return Err(ProgramError::InvalidArgument);
    }

    // If rotating authority, require new_authority to co-sign at execution time too
    if &new_auth != authority.key() {
        if accounts.len() < 4 || accounts[3].key() != &new_auth || !accounts[3].is_signer() {
            return Err(ProgramError::MissingRequiredSignature);
        }
    }

    {
        let mut d = config_pda.try_borrow_mut_data()?;
        if d.len() < CFG_SIZE || d[0..8] != CFG_DISC {
            return Err(ProgramError::InvalidAccountData);
        }
        if &d[8..40] != authority.key().as_slice() {
            return Err(ProgramError::MissingRequiredSignature);
        }
        // M-1 FIX: Reject stale proposal if an emergency UpdateConfig ran after this proposal was queued!
        if read_u32(&d, 171) != expected_nonce {
            return Err(ProgramError::InvalidAccountData);
        }
        d[8..40].copy_from_slice(&new_auth);
        d[40..72].copy_from_slice(&k0);
        d[72..104].copy_from_slice(&k1);
        d[104..136].copy_from_slice(&k2);
        d[136..168].copy_from_slice(&new_treasury);
        d[168..170].copy_from_slice(&new_fee_bps.to_le_bytes());
        let next_nonce = expected_nonce.wrapping_add(1);
        d[171..175].copy_from_slice(&next_nonce.to_le_bytes());
    }

    // Close pending_pda and refund rent lamports to authority
    let refund = pending_pda.lamports();
    *pending_pda.try_borrow_mut_lamports()? = 0;
    *authority.try_borrow_mut_lamports()? = authority
        .lamports()
        .checked_add(refund)
        .ok_or(ProgramError::ArithmeticOverflow)?;
    pending_pda.try_borrow_mut_data()?.fill(0);
    Ok(())
}

/// Ix 10: CancelConfigUpdate — Instantly cancels a queued pending config update and refunds rent.
/// Accounts: [0: authority (S,W), 1: config_pda, 2: pending_pda (W)]
fn ix_cancel_config_update(program_id: &Pubkey, accounts: &[AccountInfo]) -> ProgramResult {
    if accounts.len() < 3 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let authority = &accounts[0];
    let config_pda = &accounts[1];
    let pending_pda = &accounts[2];

    if !authority.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    assert_config_pda(program_id, config_pda)?;
    if !pending_pda.is_owned_by(program_id) {
        return Err(ProgramError::IllegalOwner);
    }
    let (expected_pending, _) = find_program_address(&[b"cfg_pending"], program_id);
    if pending_pda.key() != &expected_pending {
        return Err(ProgramError::InvalidSeeds);
    }

    {
        let cfg = config_pda.try_borrow_data()?;
        if cfg.len() < CFG_SIZE || cfg[0..8] != CFG_DISC {
            return Err(ProgramError::InvalidAccountData);
        }
        if &cfg[8..40] != authority.key().as_slice() {
            return Err(ProgramError::MissingRequiredSignature);
        }
    }
    {
        let pd = pending_pda.try_borrow_data()?;
        if pd.len() < PEND_CFG_SIZE || pd[0..8] != PEND_DISC {
            return Err(ProgramError::InvalidAccountData);
        }
    }

    let refund = pending_pda.lamports();
    *pending_pda.try_borrow_mut_lamports()? = 0;
    *authority.try_borrow_mut_lamports()? = authority
        .lamports()
        .checked_add(refund)
        .ok_or(ProgramError::ArithmeticOverflow)?;
    pending_pda.try_borrow_mut_data()?.fill(0);
    Ok(())
}
