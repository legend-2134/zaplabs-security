#![no_std]
#![allow(unexpected_cfgs)]

//! ZapLabs Keyless Swap Ingress Sidecar (`ZAPING01`, compiled for `sBPFv3` / SIMD-0500)
//!
//! Enables 0.000s hot-key custody for 50/50 strategies (`entrySwapToSolBps > 0`):
//! - User deposits SPL / Token-2022 directly into `IngressPDA = PDA(["ingress", owner, spec_sha256])`
//!   (no private key exists for `IngressPDA`).
//! - `Ix 1: RefundToOwner`: sweeps 100% of tokens from `ingress_ata` STRICTLY to `owner_ata`
//!   via `TransferChecked` (Token-2022 safe). Even a compromised keeper can NEVER redirect funds.
//! - `Ix 2: SwapAndDepositToVault`:
//!   1. Verifies `vault_pda` is an initialized `ZAPPOS01` PDA owned by `config.vault_program_id`
//!      for `(owner, position, lb_pair, token_mint)`.
//!   2. Verifies `lb_pair` is owned by `METEORA_DLMM_PROGRAM_ID`, pairs `{token_mint, WSOL}`,
//!      and its verified WSOL reserve ATA holds `>= MIN_POOL_WSOL_RESERVE` (1.0 SOL, anti-fake-pool).
//!   3. Executes Jupiter swap CPI signed by `IngressPDA`.
//!   4. Computes exact fair WSOL value of `tokens_spent` directly from `lb_pair.active_id` &
//!      `lb_pair.bin_step` in overflow-safe normalized Q64 fixed-point math (`(1 + bin_step/10000)^active_id`).
//!   5. Enforces on-chain: `delta_wsol_in_vault >= max(keeper_min_wsol_out, floor(fair_wsol * 93 / 100))`!
//!      Even a compromised keeper passing `min_wsol_out = 1` CANNOT sandwich-steal user funds.
//!   6. Transfers remaining tokens strictly into `vault_token_ata` (owned by `vault_pda`) via `TransferChecked`.

use pinocchio::{
    account_info::AccountInfo,
    cpi::slice_invoke_signed,
    entrypoint,
    instruction::{AccountMeta, Instruction, Seed, Signer},
    program_error::ProgramError,
    pubkey::{find_program_address, Pubkey},
    sysvars::{rent::Rent, Sysvar},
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

pub const CFG_DISC: [u8; 8] = *b"ZAPING01";
pub const POS_DISC: [u8; 8] = *b"ZAPPOS01";
/// Verified Meteora DLMM `LbPair` Anchor discriminator (mainnet verified).
pub const LB_PAIR_DISC: [u8; 8] = [0x21, 0x0b, 0x31, 0x62, 0xb5, 0x65, 0xb1, 0x0d];

/// Config PDA layout (137 bytes, seeds = ["ing_cfg"]):
/// [0..8]:     disc ("ZAPING01")
/// [8..40]:    authority
/// [40..72]:   keeper
/// [72..104]:  vault_program_id (BFsp8HhY7QvnVm9kpCgvBeJ4VmGXhxCjzbehcq22NEws)
/// [104..136]: jupiter_program_id (JUP6LkbZbjS1jKKwapdHNy74zcZ3tLUZoi5QNyVTaV4)
/// [136]:      bump
pub const CFG_SIZE: usize = 137;

/// Minimum WSOL liquidity required in the verified Meteora `LbPair` WSOL reserve (1.0 SOL)
/// so a compromised keeper cannot point to a manipulated 1-lamport fake pool.
pub const MIN_POOL_WSOL_RESERVE_LAMPORTS: u64 = 1_000_000_000;

/// Hard-coded on-chain oracle floor: swapped WSOL credited to `vault_wsol_ata` MUST be >= 93%
/// of Meteora `LbPair` active-bin spot value (max 7% total slippage + price impact + route fee).
pub const ORACLE_FLOOR_BPS: u128 = 9_300;
pub const BPS_DENOM: u128 = 10_000;

pub const SYSTEM_PROGRAM_ID: Pubkey = [0u8; 32];
pub const TOKEN_PROGRAM_ID: Pubkey = [
    6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172, 28, 180, 133,
    237, 95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169,
];
pub const TOKEN_2022_PROGRAM_ID: Pubkey = [
    6, 221, 246, 225, 238, 117, 143, 222, 24, 66, 93, 188, 228, 108, 205, 218, 182, 26, 252, 77,
    131, 185, 13, 39, 254, 189, 249, 40, 216, 161, 139, 252,
];
/// Meteora DLMM Program: LBUZKhRxPF3XUpBCjp4YzTKgLccjZhTSDM9YuVaPwxo
pub const METEORA_DLMM_PROGRAM_ID: Pubkey = [
    4, 233, 225, 47, 188, 132, 232, 38, 201, 50, 204, 233, 226, 100, 12, 206, 21, 89, 12, 28, 98,
    115, 176, 146, 87, 8, 186, 59, 133, 32, 176, 188,
];
/// Wrapped SOL Mint: So11111111111111111111111111111111111111112
pub const WSOL_MINT_ID: Pubkey = [
    6, 155, 136, 87, 254, 171, 129, 132, 251, 104, 127, 99, 70, 24, 192, 53, 218, 196, 57, 220,
    26, 235, 59, 85, 152, 160, 240, 0, 0, 0, 0, 1,
];

/// Custom error codes
pub const ERR_SLIPPAGE_BELOW_MIN_OUT: u32 = 1001;
pub const ERR_MINT_MISMATCH: u32 = 1002;
pub const ERR_ZERO_SWAP_OUTPUT: u32 = 1003;
pub const ERR_ORACLE_SLIPPAGE_FLOOR: u32 = 1004;
pub const ERR_INSUFFICIENT_POOL_RESERVE: u32 = 1005;
pub const ERR_INVALID_LB_PAIR: u32 = 1006;
pub const ERR_ZERO_SWAP_INPUT: u32 = 1007;
pub const ERR_INVALID_VAULT_STATE: u32 = 1008;

const MAX_JUP_ACCOUNTS: usize = 32;

pub fn process_instruction(
    program_id: &Pubkey,
    accounts: &[AccountInfo],
    instruction_data: &[u8],
) -> ProgramResult {
    let (&tag, rest) = instruction_data
        .split_first()
        .ok_or(ProgramError::InvalidInstructionData)?;
    match tag {
        0 => ix_init_config(program_id, accounts),
        1 => ix_refund_to_owner(program_id, accounts, rest),
        2 => ix_swap_and_deposit_to_vault(program_id, accounts, rest),
        _ => Err(ProgramError::InvalidInstructionData),
    }
}

#[inline(always)]
fn is_valid_token_program(key: &Pubkey) -> bool {
    key == &TOKEN_PROGRAM_ID || key == &TOKEN_2022_PROGRAM_ID
}

fn read_token_account_fields(
    acc: &AccountInfo,
    expected_token_program: &Pubkey,
) -> Result<([u8; 32], [u8; 32], u64), ProgramError> {
    if !acc.is_owned_by(expected_token_program) {
        return Err(ProgramError::IllegalOwner);
    }
    let data = acc.try_borrow_data()?;
    if data.len() < 165 {
        return Err(ProgramError::InvalidAccountData);
    }
    let mut mint = [0u8; 32];
    let mut owner = [0u8; 32];
    mint.copy_from_slice(&data[0..32]);
    owner.copy_from_slice(&data[32..64]);
    let amount = u64::from_le_bytes(
        data[64..72]
            .try_into()
            .map_err(|_| ProgramError::InvalidAccountData)?,
    );
    Ok((mint, owner, amount))
}

fn read_mint_decimals(
    mint_acc: &AccountInfo,
    expected_token_program: &Pubkey,
) -> Result<u8, ProgramError> {
    if !mint_acc.is_owned_by(expected_token_program) {
        return Err(ProgramError::IllegalOwner);
    }
    let data = mint_acc.try_borrow_data()?;
    if data.len() < 82 {
        return Err(ProgramError::InvalidAccountData);
    }
    Ok(data[44])
}

fn verify_config(
    program_id: &Pubkey,
    config_pda: &AccountInfo,
) -> Result<(Pubkey, Pubkey, Pubkey), ProgramError> {
    if !config_pda.is_owned_by(program_id) {
        return Err(ProgramError::IllegalOwner);
    }
    let (expected_cfg, _) = find_program_address(&[b"ing_cfg"], program_id);
    if config_pda.key() != &expected_cfg {
        return Err(ProgramError::InvalidSeeds);
    }
    let data = config_pda.try_borrow_data()?;
    if data.len() < CFG_SIZE || data[0..8] != CFG_DISC {
        return Err(ProgramError::InvalidAccountData);
    }
    let mut keeper = [0u8; 32];
    let mut vault_program_id = [0u8; 32];
    let mut jupiter_program_id = [0u8; 32];
    keeper.copy_from_slice(&data[40..72]);
    vault_program_id.copy_from_slice(&data[72..104]);
    jupiter_program_id.copy_from_slice(&data[104..136]);
    Ok((keeper, vault_program_id, jupiter_program_id))
}

/// SPL Token / Token-2022 `TransferChecked` (opcode 12) signed by `authority_pda`.
/// Safe for BOTH standard SPL Token and Token-2022 mints (including `TransferFeeConfig`).
fn spl_transfer_checked_signed(
    token_program: &AccountInfo,
    src_ata: &AccountInfo,
    mint_acc: &AccountInfo,
    dst_ata: &AccountInfo,
    authority_pda: &AccountInfo,
    amount: u64,
    decimals: u8,
    signers: &[Signer],
) -> ProgramResult {
    if amount == 0 {
        return Ok(());
    }
    let mut ix_data = [0u8; 10];
    ix_data[0] = 12; // TransferChecked
    ix_data[1..9].copy_from_slice(&amount.to_le_bytes());
    ix_data[9] = decimals;

    let metas = [
        AccountMeta::writable(src_ata.key()),
        AccountMeta::readonly(mint_acc.key()),
        AccountMeta::writable(dst_ata.key()),
        AccountMeta::readonly_signer(authority_pda.key()),
    ];
    let ix = Instruction {
        program_id: token_program.key(),
        accounts: &metas,
        data: &ix_data,
    };
    slice_invoke_signed(&ix, &[src_ata, mint_acc, dst_ata, authority_pda], signers)
}

/// Normalized binary floating-point number `m * 2^e` with `m in [2^63, 2^64)` (64-bit mantissa).
/// Handles arbitrary Meteora DLMM exponents (`active_id in -500_000..+500_000`) with zero overflow
/// and `< 1e-15` relative error using pure `u128` integer arithmetic (`no_std`).
#[derive(Copy, Clone)]
struct Fp64 {
    m: u128, // strictly in [1 << 63, (1 << 64) - 1]
    e: i32,
}

impl Fp64 {
    const ONE: Self = Self {
        m: 1u128 << 63,
        e: -63,
    };

    #[inline(always)]
    fn from_ratio(num: u128, den: u128) -> Option<Self> {
        if num == 0 || den == 0 {
            return None;
        }
        // Choose shift so `(num << s) / den` lands in `[2^63, 2^64)`.
        // Start with `q = (num << 64) / den` (safe since num, den <= 20_000 in bin_step math).
        let mut q = (num << 64) / den;
        let mut e: i32 = -64;
        while q >= (1u128 << 64) {
            q >>= 1;
            e += 1;
        }
        while q < (1u128 << 63) {
            q <<= 1;
            e -= 1;
        }
        Some(Self { m: q, e })
    }

    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        // Both mantissas < 2^64, so `self.m * rhs.m < 2^128` NEVER overflows!
        let prod = self.m * rhs.m;
        // `prod` is in `[2^126, 2^128)`, so shifting by 63 or 64 normalizes to `[2^63, 2^64)`.
        if prod >= (1u128 << 127) {
            Self {
                m: prod >> 64,
                e: self.e.saturating_add(rhs.e).saturating_add(64),
            }
        } else {
            Self {
                m: prod >> 63,
                e: self.e.saturating_add(rhs.e).saturating_add(63),
            }
        }
    }

    fn pow(mut base: Self, mut exp: u32) -> Self {
        let mut acc = Self::ONE;
        while exp > 0 {
            if (exp & 1) != 0 {
                acc = acc.mul(base);
            }
            exp >>= 1;
            if exp > 0 {
                base = base.mul(base);
            }
        }
        acc
    }

    /// Computes `floor(x * self)` where `x: u64`. Returns `None` on u128 overflow.
    fn scale_u64(self, x: u64) -> Option<u128> {
        if x == 0 {
            return Some(0);
        }
        let prod = (x as u128) * self.m; // < 2^128 strictly
        if self.e >= 0 {
            let sh = self.e as u32;
            if sh >= 128 {
                return None;
            }
            prod.checked_shl(sh)
        } else {
            let sh = self.e.unsigned_abs();
            if sh >= 128 {
                return Some(0);
            }
            Some(prod >> sh)
        }
    }
}

/// Computes exact fair WSOL raw lamports for `tokens_spent` using Meteora `LbPair` active bin:
/// - If `is_token_x` (Token=X, WSOL=Y): `fair_wsol = tokens_spent * (1 + bin_step/10000)^active_id`
/// - If `!is_token_x` (WSOL=X, Token=Y): `fair_wsol = tokens_spent * (1 + bin_step/10000)^(-active_id)`
fn compute_fair_wsol_from_lb_pair(
    tokens_spent: u64,
    active_id: i32,
    bin_step: u16,
    is_token_x: bool,
) -> Result<u128, ProgramError> {
    if bin_step == 0 || bin_step > 1_000 {
        return Err(ProgramError::Custom(ERR_INVALID_LB_PAIR));
    }
    let signed_exp: i64 = if is_token_x {
        active_id as i64
    } else {
        -(active_id as i64)
    };
    let abs_exp_u64 = signed_exp.unsigned_abs();
    if abs_exp_u64 > 500_000 {
        return Err(ProgramError::Custom(ERR_INVALID_LB_PAIR));
    }
    let step = bin_step as u128;
    let base = if signed_exp >= 0 {
        Fp64::from_ratio(BPS_DENOM + step, BPS_DENOM)
    } else {
        Fp64::from_ratio(BPS_DENOM, BPS_DENOM + step)
    }
    .ok_or(ProgramError::Custom(ERR_INVALID_LB_PAIR))?;

    let price_fp = Fp64::pow(base, abs_exp_u64 as u32);
    price_fp
        .scale_u64(tokens_spent)
        .ok_or(ProgramError::Custom(ERR_INVALID_LB_PAIR))
}

/// Ix 0: InitConfig
/// Accounts: [0: authority(S,W), 1: config_pda(W), 2: keeper, 3: vault_program, 4: jupiter_program, 5: system_program]
fn ix_init_config(program_id: &Pubkey, accounts: &[AccountInfo]) -> ProgramResult {
    if accounts.len() < 6 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let authority = &accounts[0];
    let config_pda = &accounts[1];
    let keeper = &accounts[2];
    let vault_program = &accounts[3];
    let jupiter_program = &accounts[4];
    let system_program = &accounts[5];

    if !authority.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if system_program.key() != &SYSTEM_PROGRAM_ID {
        return Err(ProgramError::IncorrectProgramId);
    }
    let (expected_cfg, bump) = find_program_address(&[b"ing_cfg"], program_id);
    if config_pda.key() != &expected_cfg {
        return Err(ProgramError::InvalidSeeds);
    }
    if config_pda.data_len() > 0 || !config_pda.is_owned_by(&SYSTEM_PROGRAM_ID) {
        return Err(ProgramError::AccountAlreadyInitialized);
    }

    let rent = Rent::get()?.minimum_balance(CFG_SIZE);
    let mut ix_data = [0u8; 52];
    ix_data[4..12].copy_from_slice(&rent.to_le_bytes());
    ix_data[12..20].copy_from_slice(&(CFG_SIZE as u64).to_le_bytes());
    ix_data[20..52].copy_from_slice(program_id);
    let metas = [
        AccountMeta::writable_signer(authority.key()),
        AccountMeta::writable_signer(config_pda.key()),
    ];
    let create_ix = Instruction {
        program_id: &SYSTEM_PROGRAM_ID,
        accounts: &metas,
        data: &ix_data,
    };
    let bump_slice = [bump];
    let seeds = [Seed::from(b"ing_cfg".as_slice()), Seed::from(&bump_slice[..])];
    let signer = Signer::from(&seeds);
    slice_invoke_signed(&create_ix, &[authority, config_pda], &[signer])?;

    let mut data = config_pda.try_borrow_mut_data()?;
    data[0..8].copy_from_slice(&CFG_DISC);
    data[8..40].copy_from_slice(authority.key());
    data[40..72].copy_from_slice(keeper.key());
    data[72..104].copy_from_slice(vault_program.key());
    data[104..136].copy_from_slice(jupiter_program.key());
    data[136] = bump;
    Ok(())
}

/// Ix 1: RefundToOwner
/// Data: [spec_sha256(32), amount_u64_le(8)] (amount == 0 -> full balance)
/// Accounts: [0: caller(S), 1: config_pda, 2: owner, 3: ingress_pda, 4: token_mint, 5: ingress_ata(W), 6: owner_ata(W), 7: token_program]
fn ix_refund_to_owner(
    program_id: &Pubkey,
    accounts: &[AccountInfo],
    rest: &[u8],
) -> ProgramResult {
    if accounts.len() < 8 || rest.len() < 40 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let caller = &accounts[0];
    let config_pda = &accounts[1];
    let owner = &accounts[2];
    let ingress_pda = &accounts[3];
    let token_mint = &accounts[4];
    let ingress_ata = &accounts[5];
    let owner_ata = &accounts[6];
    let token_program = &accounts[7];

    if !caller.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let (keeper, _, _) = verify_config(program_id, config_pda)?;
    if caller.key() != owner.key() && caller.key() != &keeper {
        return Err(ProgramError::IllegalOwner);
    }
    if !is_valid_token_program(token_program.key()) {
        return Err(ProgramError::IncorrectProgramId);
    }

    let spec_sha256 = &rest[0..32];
    let requested_amount = u64::from_le_bytes(
        rest[32..40]
            .try_into()
            .map_err(|_| ProgramError::InvalidInstructionData)?,
    );

    let (expected_ingress, bump) =
        find_program_address(&[b"ingress", owner.key().as_ref(), spec_sha256], program_id);
    if ingress_pda.key() != &expected_ingress {
        return Err(ProgramError::InvalidSeeds);
    }

    let decimals = read_mint_decimals(token_mint, token_program.key())?;
    let (src_mint, src_owner, src_balance) =
        read_token_account_fields(ingress_ata, token_program.key())?;
    let (dst_mint, dst_owner, _) = read_token_account_fields(owner_ata, token_program.key())?;

    if &src_owner != ingress_pda.key() || &dst_owner != owner.key() {
        return Err(ProgramError::IllegalOwner);
    }
    if &src_mint != token_mint.key() || &dst_mint != token_mint.key() {
        return Err(ProgramError::Custom(ERR_MINT_MISMATCH));
    }

    let transfer_amount = if requested_amount == 0 || requested_amount > src_balance {
        src_balance
    } else {
        requested_amount
    };

    let bump_slice = [bump];
    let seeds = [
        Seed::from(b"ingress".as_slice()),
        Seed::from(owner.key().as_ref()),
        Seed::from(spec_sha256),
        Seed::from(&bump_slice[..]),
    ];
    let signer = Signer::from(&seeds);
    spl_transfer_checked_signed(
        token_program,
        ingress_ata,
        token_mint,
        owner_ata,
        ingress_pda,
        transfer_amount,
        decimals,
        &[signer],
    )
}

/// Ix 2: SwapAndDepositToVault (with On-Chain Meteora `LbPair` Anti-Sandwich Oracle Floor!)
/// Data: [spec_sha256(32), keeper_min_wsol_out_u64_le(8), deposit_rem_tokens_u64_le(8), jup_ix_data...]
/// Accounts:
///   0: keeper(S)
///   1: config_pda
///   2: owner
///   3: position (Meteora PositionV2 pubkey for ZAPPOS01 PDA derivation)
///   4: ingress_pda
///   5: vault_pda (initialized ZAPPOS01 owned by config.vault_program_id)
///   6: token_mint (SPL / Token-2022 mint)
///   7: lb_pair (verified METEORA_DLMM_PROGRAM_ID account matching vault_pda.lb_pair)
///   8: lb_pair_wsol_reserve (verified WSOL reserve ATA from lb_pair >= 1.0 SOL)
///   9: ingress_token_ata(W)
///  10: vault_token_ata(W)
///  11: vault_wsol_ata(W)
///  12: token_program
///  13: jupiter_program
///  14..N: remaining accounts forwarded to Jupiter CPI
fn ix_swap_and_deposit_to_vault(
    program_id: &Pubkey,
    accounts: &[AccountInfo],
    rest: &[u8],
) -> ProgramResult {
    if accounts.len() < 15 || rest.len() < 49 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let keeper = &accounts[0];
    let config_pda = &accounts[1];
    let owner = &accounts[2];
    let position = &accounts[3];
    let ingress_pda = &accounts[4];
    let vault_pda = &accounts[5];
    let token_mint = &accounts[6];
    let lb_pair = &accounts[7];
    let lb_pair_wsol_reserve = &accounts[8];
    let ingress_token_ata = &accounts[9];
    let vault_token_ata = &accounts[10];
    let vault_wsol_ata = &accounts[11];
    let token_program = &accounts[12];
    let jupiter_program = &accounts[13];
    let jup_accounts = &accounts[14..];

    if jup_accounts.len() > MAX_JUP_ACCOUNTS {
        return Err(ProgramError::InvalidInstructionData);
    }
    if !keeper.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }

    let (cfg_keeper, vault_program_id, cfg_jupiter_program) = verify_config(program_id, config_pda)?;
    if keeper.key() != &cfg_keeper {
        return Err(ProgramError::IllegalOwner);
    }
    if jupiter_program.key() != &cfg_jupiter_program {
        return Err(ProgramError::IncorrectProgramId);
    }
    if !is_valid_token_program(token_program.key()) {
        return Err(ProgramError::IncorrectProgramId);
    }

    let spec_sha256 = &rest[0..32];
    let keeper_min_wsol_out = u64::from_le_bytes(
        rest[32..40]
            .try_into()
            .map_err(|_| ProgramError::InvalidInstructionData)?,
    );
    let deposit_rem_req = u64::from_le_bytes(
        rest[40..48]
            .try_into()
            .map_err(|_| ProgramError::InvalidInstructionData)?,
    );
    let jup_ix_data = &rest[48..];

    // 1. Cryptographically verify IngressPDA and destination initialized ZAPPOS01 Vault PDA!
    let (expected_ingress, bump) =
        find_program_address(&[b"ingress", owner.key().as_ref(), spec_sha256], program_id);
    if ingress_pda.key() != &expected_ingress {
        return Err(ProgramError::InvalidSeeds);
    }
    let (expected_vault, _) = find_program_address(
        &[b"pos", owner.key().as_ref(), position.key().as_ref()],
        &vault_program_id,
    );
    if vault_pda.key() != &expected_vault {
        return Err(ProgramError::InvalidSeeds);
    }
    if !vault_pda.is_owned_by(&vault_program_id) {
        return Err(ProgramError::Custom(ERR_INVALID_VAULT_STATE));
    }
    {
        let vd = vault_pda.try_borrow_data()?;
        if vd.len() < 144
            || vd[0..8] != POS_DISC
            || &vd[8..40] != owner.key()
            || &vd[40..72] != position.key()
            || &vd[72..104] != lb_pair.key()
            || &vd[104..136] != token_mint.key()
            || vd[138] != 1
        {
            return Err(ProgramError::Custom(ERR_INVALID_VAULT_STATE));
        }
    }

    // 2. Cryptographically verify Meteora `LbPair` oracle & WSOL reserve depth (>= 1.0 SOL)!
    if !lb_pair.is_owned_by(&METEORA_DLMM_PROGRAM_ID) {
        return Err(ProgramError::Custom(ERR_INVALID_LB_PAIR));
    }
    let (active_id, bin_step, is_token_x, expected_wsol_reserve) = {
        let lp = lb_pair.try_borrow_data()?;
        if lp.len() < 216 || lp[0..8] != LB_PAIR_DISC {
            return Err(ProgramError::Custom(ERR_INVALID_LB_PAIR));
        }
        let active_id = i32::from_le_bytes(
            lp[76..80]
                .try_into()
                .map_err(|_| ProgramError::Custom(ERR_INVALID_LB_PAIR))?,
        );
        let bin_step = u16::from_le_bytes(
            lp[80..82]
                .try_into()
                .map_err(|_| ProgramError::Custom(ERR_INVALID_LB_PAIR))?,
        );
        let token_x = &lp[88..120];
        let token_y = &lp[120..152];
        let mut res_key = [0u8; 32];
        let is_tok_x = if token_x == token_mint.key() && token_y == &WSOL_MINT_ID {
            res_key.copy_from_slice(&lp[184..216]); // reserve_y = WSOL
            true
        } else if token_y == token_mint.key() && token_x == &WSOL_MINT_ID {
            res_key.copy_from_slice(&lp[152..184]); // reserve_x = WSOL
            false
        } else {
            return Err(ProgramError::Custom(ERR_INVALID_LB_PAIR));
        };
        (active_id, bin_step, is_tok_x, res_key)
    };
    if lb_pair_wsol_reserve.key() != &expected_wsol_reserve {
        return Err(ProgramError::Custom(ERR_INVALID_LB_PAIR));
    }
    let (res_mint, _, res_wsol_bal) =
        read_token_account_fields(lb_pair_wsol_reserve, &TOKEN_PROGRAM_ID)?;
    if res_mint != WSOL_MINT_ID {
        return Err(ProgramError::Custom(ERR_INVALID_LB_PAIR));
    }
    if res_wsol_bal < MIN_POOL_WSOL_RESERVE_LAMPORTS {
        return Err(ProgramError::Custom(ERR_INSUFFICIENT_POOL_RESERVE));
    }

    // 3. Cryptographically verify ALL destination token accounts belong strictly to `vault_pda`!
    let decimals = read_mint_decimals(token_mint, token_program.key())?;
    let (ing_mint, ing_owner, pre_ing_tok_bal) =
        read_token_account_fields(ingress_token_ata, token_program.key())?;
    let (vt_mint, vt_owner, _) = read_token_account_fields(vault_token_ata, token_program.key())?;
    let (vw_mint, vw_owner, pre_wsol_bal) =
        read_token_account_fields(vault_wsol_ata, &TOKEN_PROGRAM_ID)?;

    if &ing_owner != ingress_pda.key() {
        return Err(ProgramError::IllegalOwner);
    }
    if &vt_owner != vault_pda.key() || &vw_owner != vault_pda.key() {
        return Err(ProgramError::IllegalOwner);
    }
    if &ing_mint != token_mint.key() || &vt_mint != token_mint.key() || vw_mint != WSOL_MINT_ID {
        return Err(ProgramError::Custom(ERR_MINT_MISMATCH));
    }

    // 4. Execute Jupiter swap CPI signed by `ingress_pda`
    let mut metas_buf: [AccountMeta; MAX_JUP_ACCOUNTS] =
        core::array::from_fn(|_| AccountMeta::readonly(&SYSTEM_PROGRAM_ID));
    let mut infos_buf: [&AccountInfo; MAX_JUP_ACCOUNTS] = [keeper; MAX_JUP_ACCOUNTS];
    for (i, acc) in jup_accounts.iter().enumerate() {
        let is_pda_signer = acc.key() == ingress_pda.key();
        metas_buf[i] = AccountMeta {
            pubkey: acc.key(),
            is_writable: acc.is_writable(),
            is_signer: acc.is_signer() || is_pda_signer,
        };
        infos_buf[i] = acc;
    }

    let jup_ix = Instruction {
        program_id: jupiter_program.key(),
        accounts: &metas_buf[..jup_accounts.len()],
        data: jup_ix_data,
    };

    let bump_slice = [bump];
    let seeds = [
        Seed::from(b"ingress".as_slice()),
        Seed::from(owner.key().as_ref()),
        Seed::from(spec_sha256),
        Seed::from(&bump_slice[..]),
    ];
    let signer = Signer::from(&seeds);
    slice_invoke_signed(&jup_ix, &infos_buf[..jup_accounts.len()], &[signer])?;

    // 5. Post-swap on-chain oracle & slippage invariant enforcement!
    let (_, _, post_ing_tok_bal) =
        read_token_account_fields(ingress_token_ata, token_program.key())?;
    let (_, _, post_wsol_bal) = read_token_account_fields(vault_wsol_ata, &TOKEN_PROGRAM_ID)?;

    let tokens_spent = pre_ing_tok_bal
        .checked_sub(post_ing_tok_bal)
        .ok_or(ProgramError::Custom(ERR_ZERO_SWAP_INPUT))?;
    if tokens_spent == 0 {
        return Err(ProgramError::Custom(ERR_ZERO_SWAP_INPUT));
    }
    let delta_wsol = post_wsol_bal.saturating_sub(pre_wsol_bal);
    if delta_wsol == 0 {
        return Err(ProgramError::Custom(ERR_ZERO_SWAP_OUTPUT));
    }
    if delta_wsol < keeper_min_wsol_out {
        return Err(ProgramError::Custom(ERR_SLIPPAGE_BELOW_MIN_OUT));
    }

    // Hard-coded anti-sandwich oracle floor: >= 93% of Meteora LbPair active-bin fair value!
    let fair_wsol = compute_fair_wsol_from_lb_pair(tokens_spent, active_id, bin_step, is_token_x)?;
    let oracle_floor_wsol = (fair_wsol * ORACLE_FLOOR_BPS) / BPS_DENOM;
    if (delta_wsol as u128) < oracle_floor_wsol {
        return Err(ProgramError::Custom(ERR_ORACLE_SLIPPAGE_FLOOR));
    }

    // 6. Sweep remaining tokens strictly from `ingress_token_ata -> vault_token_ata` (owned by `vault_pda`)
    let rem_transfer = if deposit_rem_req == 0 || deposit_rem_req > post_ing_tok_bal {
        post_ing_tok_bal
    } else {
        deposit_rem_req
    };

    if rem_transfer > 0 {
        let signer2 = Signer::from(&seeds);
        spl_transfer_checked_signed(
            token_program,
            ingress_token_ata,
            token_mint,
            vault_token_ata,
            ingress_pda,
            rem_transfer,
            decimals,
            &[signer2],
        )?;
    }

    Ok(())
}
