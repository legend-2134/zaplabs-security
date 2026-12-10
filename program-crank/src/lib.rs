#![no_std]
#![allow(unexpected_cfgs)]

//! ZapLabs Permissionless Rule-Verified Crank (`ZAPCRANK01`, compiled for `sBPFv3` / SIMD-0500)
//!
//! Decentralizes Meteora DLMM rebalancing across immutable `ZAPPOS01` (`BFsp8HhY...`) vaults:
//! - ANY Solana wallet (zero whitelist) can invoke `Ix 1: PermissionlessCrank`!
//! - `ZAPCRANK01` signs `ZAPPOS01::Ix 3 (MeteoraCpi)` using its 0-byte PDA
//!   `crank_signer = PDA(["crank_signer"], ZAPCRANK01)` (registered as `ZAPPOS01 Config.keeper_2`).
//! - Before signing ANY CPI, Rust BPF mathematically enforces:
//!   1. `VaultSpecPDA` (`ZAPCRK01`, 216B) is immutable & bound to `(vault_pda, owner, lb_pair, ZAPSPEC1[48], rent_payer)`.
//!   2. Live Meteora `LbPair` (`owner == LBUZKhRx...`, `disc == LB_PAIR_DISC`) `active_id` drifted
//!      `>= trigger_drift_bins` AND `Clock::now - last_rebalance_ts >= cooldown_sec`.
//!   3. Live Meteora `PositionV2` (`owner == LBUZKhRx...`, `disc == POSITION_V2_DISC`, matching `vault.position`
//!      & `vault.lb_pair` & `owner == vault_pda`) supplies exact 69-bin envelope `[lower_bin_id, upper_bin_id]`
//!      for deterministic boundary clamping (never bricks near 69-bin edge; never breaches `cost_basis_bin` floor).
//!   4. Optional `RemoveLiquidity` CPI is strictly `RemoveRange/RemoveAll` (NEVER `ClosePosition`), targets
//!      canonical vault ATAs, and is ALWAYS paired atomically with rule-verified `AddLiquidityByStrategy` (`V1`/`V2`).
//!   5. Anti-Grief Post-Remove Balance Verification: `AddLiquidity` MUST deploy `>= 98%` of post-remove
//!      canonical vault ATA balance(s) (blocking `RemoveAll + Add(0, 1)` de-activation griefing!) and cannot
//!      remove an active opposite side without re-deploying it (supports atomic `SPLIT_DUAL` for `askShape != bidShape`).
//!   6. `Ix 2: CloseVaultSpec` reclaims `VaultSpecPDA` rent strictly back to `rent_payer` once `vault_pda` is
//!      closed on-chain (permissionless GC) or voluntarily closed by `vault.owner`.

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

pub const SPEC_PDA_DISC: [u8; 8] = *b"ZAPCRK01";
pub const ZAPSPEC_MAGIC: [u8; 8] = *b"ZAPSPEC1";
pub const POS_DISC: [u8; 8] = *b"ZAPPOS01";
pub const CFG_DISC: [u8; 8] = *b"ZAPCFG01";
pub const LB_PAIR_DISC: [u8; 8] = [0x21, 0x0b, 0x31, 0x62, 0xb5, 0x65, 0xb1, 0x0d];
pub const POSITION_V2_DISC: [u8; 8] = [117, 176, 212, 199, 245, 180, 133, 182];

/// VaultSpecPDA layout (216 bytes, seeds = ["spec", vault_pda]):
/// [0..8]:     disc ("ZAPCRK01")
/// [8..40]:    vault_pda (ZAPPOS01 PDA)
/// [40..72]:   owner (immutable user wallet)
/// [72..104]:  lb_pair (Meteora LbPair pubkey)
/// [104..152]: zap_spec_48 (immutable 48-byte ZAPSPEC1 commitment)
/// [152..154]: trigger_drift_bins (u16 LE, >= 1)
/// [154..158]: cooldown_sec (u32 LE)
/// [158..160]: max_slippage_bps (u16 LE, <= 1000)
/// [160..164]: cost_basis_bin (i32 LE)
/// [164..168]: last_center_bin (i32 LE)
/// [168..176]: last_rebalance_ts (i64 LE)
/// [176]:      is_token_x (u8: 1 if token == X, 0 if inverted token == Y)
/// [177]:      bump (u8)
/// [178..184]: reserved
/// [184..216]: rent_payer (Pubkey receiving rent upon CloseVaultSpec)
pub const SPEC_PDA_SIZE: usize = 216;

pub const SYSTEM_PROGRAM_ID: Pubkey = [0u8; 32];
/// Immutable ZAPPOS01 Vault Program: BFsp8HhY7QvnVm9kpCgvBeJ4VmGXhxCjzbehcq22NEws
pub const ZAPPOS01_PROGRAM_ID: Pubkey = [
    152, 100, 116, 88, 209, 10, 144, 37, 97, 253, 84, 230, 197, 154, 45, 90, 250, 84, 116, 202,
    31, 129, 135, 254, 46, 41, 106, 136, 147, 226, 84, 186,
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
/// SPL Token Program: TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA
pub const TOKEN_PROGRAM_ID: Pubkey = [
    6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172, 28, 180, 133, 237,
    95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169,
];
/// Token-2022 Program: TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb
pub const TOKEN_2022_PROGRAM_ID: Pubkey = [
    6, 221, 246, 225, 238, 117, 143, 222, 24, 66, 93, 188, 228, 108, 205, 218, 182, 26, 252, 77,
    131, 185, 13, 39, 254, 189, 249, 40, 216, 161, 139, 252,
];
/// Associated Token Account Program: ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL
pub const ASSOCIATED_TOKEN_PROGRAM_ID: Pubkey = [
    140, 151, 37, 143, 78, 36, 137, 241, 187, 61, 16, 41, 20, 142, 13, 131, 11, 90, 19, 153, 218,
    255, 16, 132, 4, 142, 123, 216, 219, 233, 248, 89,
];

/// Whitelisted Meteora DLMM discriminators for permissionless in-place rebalances
const DISC_ADD_LIQ_V1: [u8; 8] = [7, 3, 150, 127, 148, 40, 61, 200];
const DISC_ADD_LIQ_V2: [u8; 8] = [3, 221, 149, 218, 111, 141, 118, 213];
const DISC_REMOVE_RANGE_V1: [u8; 8] = [26, 82, 102, 152, 240, 74, 105, 26];
const DISC_REMOVE_RANGE_V2: [u8; 8] = [204, 2, 195, 145, 53, 145, 145, 205];
const DISC_REMOVE_ALL: [u8; 8] = [10, 51, 61, 35, 112, 105, 24, 85];

/// Custom error codes (2001..2020)
pub const ERR_DRIFT_NOT_MET: u32 = 2001;
pub const ERR_COOLDOWN_NOT_MET: u32 = 2002;
pub const ERR_SPEC_BIN_MISMATCH: u32 = 2003;
pub const ERR_COST_FLOOR_VIOLATION: u32 = 2004;
pub const ERR_SPEC_SHAPE_MISMATCH: u32 = 2005;
pub const ERR_SLIPPAGE_EXCEEDED: u32 = 2006;
pub const ERR_INVALID_ZAPSPEC: u32 = 2007;
pub const ERR_INVALID_LB_PAIR: u32 = 2008;
pub const ERR_INVALID_VAULT_STATE: u32 = 2009;
pub const ERR_UNAUTHORIZED_REGISTRAR: u32 = 2010;
pub const ERR_DISALLOWED_METEORA_IX: u32 = 2011;
pub const ERR_SIDE_DISABLED_IN_SPEC: u32 = 2012;
pub const ERR_INVALID_POSITION_ACCOUNT: u32 = 2013;
pub const ERR_ENVELOPE_EMPTY: u32 = 2014;
pub const ERR_INSUFFICIENT_LIQUIDITY_DEPLOYED: u32 = 2015;
pub const ERR_STRANDED_LIQUIDITY_GRIEF: u32 = 2016;
pub const ERR_INVALID_VAULT_ATA: u32 = 2017;
pub const ERR_ACTIVE_BIN_MISMATCH: u32 = 2018;
pub const ERR_UNAUTHORIZED_CLOSE_SPEC: u32 = 2019;
pub const ERR_UNREMOVED_LIQUIDITY_GRIEF: u32 = 2020;

const MAX_ZAPPOS_CPI_ACCOUNTS: usize = 36; // 4 ZAPPOS01 prefix accounts + up to 32 Meteora CPI accounts
const MAX_METEORA_IX_DATA: usize = 512;
const MAX_KEEPER_ADD_LIQ_SLIPPAGE_BINS: i32 = 100;

pub fn process_instruction(
    program_id: &Pubkey,
    accounts: &[AccountInfo],
    instruction_data: &[u8],
) -> ProgramResult {
    let (&tag, rest) = instruction_data
        .split_first()
        .ok_or(ProgramError::InvalidInstructionData)?;
    match tag {
        0 => ix_register_vault_spec(program_id, accounts, rest),
        1 => ix_permissionless_crank(program_id, accounts, rest),
        2 => ix_close_vault_spec(program_id, accounts),
        _ => Err(ProgramError::InvalidInstructionData),
    }
}

#[inline(always)]
fn read_i16(b: &[u8], off: usize) -> i16 {
    i16::from_le_bytes([b[off], b[off + 1]])
}

#[inline(always)]
fn read_u16(b: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([b[off], b[off + 1]])
}

#[inline(always)]
fn read_i32(b: &[u8], off: usize) -> i32 {
    i32::from_le_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]])
}

#[inline(always)]
fn read_u32(b: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]])
}

#[inline(always)]
fn read_u64(b: &[u8], off: usize) -> u64 {
    u64::from_le_bytes([
        b[off],
        b[off + 1],
        b[off + 2],
        b[off + 3],
        b[off + 4],
        b[off + 5],
        b[off + 6],
        b[off + 7],
    ])
}

#[inline(always)]
fn read_i64(b: &[u8], off: usize) -> i64 {
    i64::from_le_bytes([
        b[off],
        b[off + 1],
        b[off + 2],
        b[off + 3],
        b[off + 4],
        b[off + 5],
        b[off + 6],
        b[off + 7],
    ])
}

#[inline(always)]
fn min_required_deploy(avail: u64) -> u64 {
    if avail == 0 {
        0
    } else {
        core::cmp::max(1, avail.saturating_sub(avail / 50))
    }
}

/// Pre-funded-PDA-safe SystemProgram account creation (`Transfer(shortfall) + Allocate + Assign`).
/// Prevents 1-lamport griefing DoS against deterministic `VaultSpecPDA` addresses.
fn create_pda_account(
    payer: &AccountInfo,
    pda: &AccountInfo,
    space: usize,
    owner_program: &Pubkey,
    signers: &[Signer],
) -> ProgramResult {
    let rent_min = Rent::get()?.minimum_balance(space);
    let current = pda.lamports();
    if current < rent_min {
        let shortfall = rent_min - current;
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

    let mut assign_data = [0u8; 36];
    assign_data[0..4].copy_from_slice(&1u32.to_le_bytes()); // SystemInstruction::Assign
    assign_data[4..36].copy_from_slice(owner_program);
    let assign_metas = [AccountMeta::writable_signer(pda.key())];
    let assign_ix = Instruction {
        program_id: &SYSTEM_PROGRAM_ID,
        accounts: &assign_metas,
        data: &assign_data,
    };
    slice_invoke_signed(&assign_ix, &[pda], signers)
}

/// Validates 48-byte ZAPSPEC1 header, version, and ask/bid shape/offset consistency.
fn validate_zap_spec_48(spec: &[u8]) -> Result<(), ProgramError> {
    if spec.len() != 48 || spec[0..8] != ZAPSPEC_MAGIC || spec[8] != 1 {
        return Err(ProgramError::Custom(ERR_INVALID_ZAPSPEC));
    }
    let ask_min = read_i16(spec, 12);
    let ask_max = read_i16(spec, 14);
    let ask_shape = spec[16];
    let bid_min = read_i16(spec, 17);
    let bid_max = read_i16(spec, 19);
    let bid_shape = spec[21];

    if ask_shape > 3 || bid_shape > 3 || (ask_shape == 0 && bid_shape == 0) {
        return Err(ProgramError::Custom(ERR_INVALID_ZAPSPEC));
    }
    if ask_shape != 0 && (ask_min < 0 || ask_min > ask_max || (ask_max as i32 - ask_min as i32) > 69) {
        return Err(ProgramError::Custom(ERR_INVALID_ZAPSPEC));
    }
    if bid_shape != 0 && (bid_max > 0 || bid_min > bid_max || (bid_max as i32 - bid_min as i32) > 69) {
        return Err(ProgramError::Custom(ERR_INVALID_ZAPSPEC));
    }
    Ok(())
}

/// Verifies `ata` is the canonical SPL/Token-2022 Associated Token Account for `(vault_pda, expected_mint)`
/// and returns its live token balance (`amount` at offset 64).
fn verify_canonical_vault_ata_and_read_amount(
    ata: &AccountInfo,
    vault_pda: &Pubkey,
    expected_mint: &Pubkey,
) -> Result<u64, ProgramError> {
    let tok_prog = if ata.is_owned_by(&TOKEN_PROGRAM_ID) {
        &TOKEN_PROGRAM_ID
    } else if ata.is_owned_by(&TOKEN_2022_PROGRAM_ID) {
        &TOKEN_2022_PROGRAM_ID
    } else {
        return Err(ProgramError::Custom(ERR_INVALID_VAULT_ATA));
    };

    let (expected_ata, _) = find_program_address(
        &[vault_pda.as_ref(), tok_prog.as_ref(), expected_mint.as_ref()],
        &ASSOCIATED_TOKEN_PROGRAM_ID,
    );
    if ata.key() != &expected_ata {
        return Err(ProgramError::Custom(ERR_INVALID_VAULT_ATA));
    }

    let d = ata.try_borrow_data()?;
    if d.len() < 72 || &d[0..32] != expected_mint.as_ref() || &d[32..64] != vault_pda.as_ref() {
        return Err(ProgramError::Custom(ERR_INVALID_VAULT_ATA));
    }
    Ok(read_u64(&d, 64))
}

#[derive(Clone, Copy)]
struct ClampedTarget {
    min_bin: i32,
    max_bin: i32,
    shape: u8,
}

/// Computes exact deterministic `[min_bin, max_bin, shape]` for a side (`1=ASK`, `2=BID`, `3=DUAL`),
/// applying `cost_basis_bin` floor BEFORE clamping strictly inside `PositionV2`'s `[pos_lower, pos_upper]`.
fn compute_clamped_side_range(
    zap_spec_48: &[u8; 48],
    is_token_x: bool,
    active_id: i32,
    cost_basis_bin: i32,
    pos_lower: i32,
    pos_upper: i32,
    side: u8, // 1=ASK, 2=BID, 3=DUAL
) -> Result<ClampedTarget, ProgramError> {
    let ask_min_off = read_i16(zap_spec_48, 12) as i32;
    let ask_max_off = read_i16(zap_spec_48, 14) as i32;
    let ask_shape = zap_spec_48[16];
    let bid_min_off = read_i16(zap_spec_48, 17) as i32;
    let bid_max_off = read_i16(zap_spec_48, 19) as i32;
    let bid_shape = zap_spec_48[21];
    let cost_floor_locked = (zap_spec_48[22] & 1) != 0;

    match side {
        1 => {
            if ask_shape == 0 {
                return Err(ProgramError::Custom(ERR_SIDE_DISABLED_IN_SPEC));
            }
            if is_token_x {
                let raw_min = active_id.saturating_add(ask_min_off);
                let raw_max = active_id.saturating_add(ask_max_off);
                let floor_min = if cost_floor_locked {
                    let fm = core::cmp::max(raw_min, cost_basis_bin);
                    if fm > raw_max {
                        return Err(ProgramError::Custom(ERR_COST_FLOOR_VIOLATION));
                    }
                    fm
                } else {
                    raw_min
                };
                let min_bin = core::cmp::max(pos_lower, floor_min);
                let max_bin = core::cmp::min(pos_upper, raw_max);
                if min_bin > max_bin {
                    return Err(ProgramError::Custom(ERR_ENVELOPE_EMPTY));
                }
                Ok(ClampedTarget {
                    min_bin,
                    max_bin,
                    shape: ask_shape,
                })
            } else {
                let raw_min = active_id.saturating_sub(ask_max_off);
                let raw_max = active_id.saturating_sub(ask_min_off);
                let ceil_max = if cost_floor_locked {
                    let cm = core::cmp::min(raw_max, cost_basis_bin);
                    if raw_min > cm {
                        return Err(ProgramError::Custom(ERR_COST_FLOOR_VIOLATION));
                    }
                    cm
                } else {
                    raw_max
                };
                let min_bin = core::cmp::max(pos_lower, raw_min);
                let max_bin = core::cmp::min(pos_upper, ceil_max);
                if min_bin > max_bin {
                    return Err(ProgramError::Custom(ERR_ENVELOPE_EMPTY));
                }
                Ok(ClampedTarget {
                    min_bin,
                    max_bin,
                    shape: ask_shape,
                })
            }
        }
        2 => {
            if bid_shape == 0 {
                return Err(ProgramError::Custom(ERR_SIDE_DISABLED_IN_SPEC));
            }
            let (raw_min, raw_max) = if is_token_x {
                (
                    active_id.saturating_add(bid_min_off),
                    active_id.saturating_add(bid_max_off),
                )
            } else {
                (
                    active_id.saturating_sub(bid_max_off),
                    active_id.saturating_sub(bid_min_off),
                )
            };
            let min_bin = core::cmp::max(pos_lower, raw_min);
            let max_bin = core::cmp::min(pos_upper, raw_max);
            if min_bin > max_bin {
                return Err(ProgramError::Custom(ERR_ENVELOPE_EMPTY));
            }
            Ok(ClampedTarget {
                min_bin,
                max_bin,
                shape: bid_shape,
            })
        }
        3 => {
            if ask_shape == 0 || bid_shape == 0 || ask_shape != bid_shape {
                return Err(ProgramError::Custom(ERR_SIDE_DISABLED_IN_SPEC));
            }
            if is_token_x {
                let raw_min = active_id.saturating_add(bid_min_off);
                let raw_max = active_id.saturating_add(ask_max_off);
                let floor_min = if cost_floor_locked {
                    let fm = core::cmp::max(raw_min, cost_basis_bin);
                    if fm > raw_max {
                        return Err(ProgramError::Custom(ERR_COST_FLOOR_VIOLATION));
                    }
                    fm
                } else {
                    raw_min
                };
                let min_bin = core::cmp::max(pos_lower, floor_min);
                let max_bin = core::cmp::min(pos_upper, raw_max);
                if min_bin > max_bin {
                    return Err(ProgramError::Custom(ERR_ENVELOPE_EMPTY));
                }
                Ok(ClampedTarget {
                    min_bin,
                    max_bin,
                    shape: ask_shape,
                })
            } else {
                let raw_min = active_id.saturating_sub(ask_max_off);
                let raw_max = active_id.saturating_sub(bid_min_off);
                let ceil_max = if cost_floor_locked {
                    let cm = core::cmp::min(raw_max, cost_basis_bin);
                    if raw_min > cm {
                        return Err(ProgramError::Custom(ERR_COST_FLOOR_VIOLATION));
                    }
                    cm
                } else {
                    raw_max
                };
                let min_bin = core::cmp::max(pos_lower, raw_min);
                let max_bin = core::cmp::min(pos_upper, ceil_max);
                if min_bin > max_bin {
                    return Err(ProgramError::Custom(ERR_ENVELOPE_EMPTY));
                }
                Ok(ClampedTarget {
                    min_bin,
                    max_bin,
                    shape: ask_shape,
                })
            }
        }
        _ => Err(ProgramError::InvalidInstructionData),
    }
}

/// Validates a Meteora `AddLiquidityByStrategy` (`V1`/`V2`) payload against exact clamped target bounds,
/// live `active_id`, `max_slippage_bps`, `cost_basis_bin` floor, and `StrategyType` shape.
/// Returns `(amount_x, amount_y)`.
fn verify_add_liquidity_payload(
    add_data: &[u8],
    target: ClampedTarget,
    active_id: i32,
    bin_step: u16,
    max_slippage_bps: u16,
    is_token_x: bool,
    cost_floor_locked: bool,
    cost_basis_bin: i32,
    check_cost_floor: bool,
) -> Result<(u64, u64), ProgramError> {
    if add_data.len() < 105 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let add_disc = &add_data[0..8];
    if add_disc != DISC_ADD_LIQ_V1 && add_disc != DISC_ADD_LIQ_V2 {
        return Err(ProgramError::Custom(ERR_DISALLOWED_METEORA_IX));
    }

    let ix_amount_x = read_u64(add_data, 8);
    let ix_amount_y = read_u64(add_data, 16);
    let ix_active_id = read_i32(add_data, 24);
    let ix_max_slip = read_i32(add_data, 28);
    let ix_min_bin = read_i32(add_data, 32);
    let ix_max_bin = read_i32(add_data, 36);
    let ix_strategy_type = add_data[40];

    if ix_active_id != active_id {
        return Err(ProgramError::Custom(ERR_ACTIVE_BIN_MISMATCH));
    }

    let max_allowed_slip_bins = core::cmp::min(
        MAX_KEEPER_ADD_LIQ_SLIPPAGE_BINS,
        core::cmp::max(
            1,
            ((max_slippage_bps as i32) + (bin_step as i32) - 1) / (bin_step as i32),
        ),
    );
    if ix_max_slip < 0 || ix_max_slip > max_allowed_slip_bins {
        return Err(ProgramError::Custom(ERR_SLIPPAGE_EXCEEDED));
    }

    if check_cost_floor && cost_floor_locked {
        if is_token_x && ix_min_bin < cost_basis_bin {
            return Err(ProgramError::Custom(ERR_COST_FLOOR_VIOLATION));
        }
        if !is_token_x && ix_max_bin > cost_basis_bin {
            return Err(ProgramError::Custom(ERR_COST_FLOOR_VIOLATION));
        }
    }

    // Exact 0-bin-tolerance enforcement against deterministic clamped target!
    if ix_min_bin != target.min_bin || ix_max_bin != target.max_bin {
        return Err(ProgramError::Custom(ERR_SPEC_BIN_MISMATCH));
    }

    // Strictly allow ImBalanced StrategyType variants ONLY (6=SpotImBalanced, 7=CurveImBalanced, 8=BidAskImBalanced).
    // Blocks `SpotBalanced (3..=5)` griefing where 1-unit dust caps the opposite side to 0!
    if ix_strategy_type < 6 || ix_strategy_type > 8 {
        return Err(ProgramError::Custom(ERR_SPEC_SHAPE_MISMATCH));
    }
    let ix_shape = ix_strategy_type - 5; // 6->1(SPOT), 7->2(CURVE), 8->3(BID_ASK)
    if ix_shape != target.shape {
        return Err(ProgramError::Custom(ERR_SPEC_SHAPE_MISMATCH));
    }

    Ok((ix_amount_x, ix_amount_y))
}

/// Ix 0: RegisterVaultSpec (Immutable One-Time Binding of ZAPSPEC1 to an Active ZAPPOS01 Vault)
/// Data (64 bytes after tag):
///   [0..48]:  zap_spec_48 ([u8; 48])
///   [48..50]: trigger_drift_bins (u16 LE, >= 1)
///   [50..54]: cooldown_sec (u32 LE)
///   [54..56]: max_slippage_bps (u16 LE, <= 1000)
///   [56..60]: cost_basis_bin (i32 LE)
///   [60..64]: initial_center_bin (i32 LE)
/// Accounts:
///   0: payer (S, W — recorded as `rent_payer` for `Ix 2: CloseVaultSpec`)
///   1: registrar (S — must be vault.owner OR authorized ZAPPOS01 keeper when owner_locked == 0)
///   2: zappos_config_pda (verified ["cfg"] owned by ZAPPOS01)
///   3: vault_pda (verified ZAPPOS01, status == OPEN)
///   4: lb_pair (verified METEORA_DLMM_PROGRAM_ID matching vault_pda.lb_pair)
///   5: vault_spec_pda (W, ["spec", vault_pda])
///   6: system_program
fn ix_register_vault_spec(
    program_id: &Pubkey,
    accounts: &[AccountInfo],
    rest: &[u8],
) -> ProgramResult {
    if accounts.len() < 7 || rest.len() < 64 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let payer = &accounts[0];
    let registrar = &accounts[1];
    let zappos_config_pda = &accounts[2];
    let vault_pda = &accounts[3];
    let lb_pair = &accounts[4];
    let vault_spec_pda = &accounts[5];
    let system_program = &accounts[6];

    if !payer.is_signer() || !registrar.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if system_program.key() != &SYSTEM_PROGRAM_ID {
        return Err(ProgramError::IncorrectProgramId);
    }

    let zap_spec_48 = &rest[0..48];
    validate_zap_spec_48(zap_spec_48)?;
    let trigger_drift_bins = read_u16(rest, 48);
    let cooldown_sec = read_u32(rest, 50);
    let max_slippage_bps = read_u16(rest, 54);
    let cost_basis_bin = read_i32(rest, 56);
    let initial_center_bin = read_i32(rest, 60);

    if trigger_drift_bins == 0 || max_slippage_bps == 0 || max_slippage_bps > 1_000 {
        return Err(ProgramError::Custom(ERR_INVALID_ZAPSPEC));
    }

    // 1. Verify ZAPPOS01 vault_pda
    if !vault_pda.is_owned_by(&ZAPPOS01_PROGRAM_ID) {
        return Err(ProgramError::Custom(ERR_INVALID_VAULT_STATE));
    }
    let (vault_owner, vault_lb_pair, vault_token_mint, owner_locked) = {
        let vd = vault_pda.try_borrow_data()?;
        if vd.len() < 144 || vd[0..8] != POS_DISC || vd[138] != 1 {
            return Err(ProgramError::Custom(ERR_INVALID_VAULT_STATE));
        }
        let mut o = [0u8; 32];
        let mut lp = [0u8; 32];
        let mut tm = [0u8; 32];
        o.copy_from_slice(&vd[8..40]);
        lp.copy_from_slice(&vd[72..104]);
        tm.copy_from_slice(&vd[104..136]);
        (o, lp, tm, vd[139] == 1)
    };

    // 2. Verify registrar is vault.owner OR authorized ZAPPOS01 keeper (only if unlocked!)
    if registrar.key() != &vault_owner {
        if owner_locked {
            return Err(ProgramError::Custom(ERR_UNAUTHORIZED_REGISTRAR));
        }
        let (expected_cfg, _) = find_program_address(&[b"cfg"], &ZAPPOS01_PROGRAM_ID);
        if zappos_config_pda.key() != &expected_cfg
            || !zappos_config_pda.is_owned_by(&ZAPPOS01_PROGRAM_ID)
        {
            return Err(ProgramError::Custom(ERR_UNAUTHORIZED_REGISTRAR));
        }
        let cfg = zappos_config_pda.try_borrow_data()?;
        if cfg.len() < 176 || cfg[0..8] != CFG_DISC {
            return Err(ProgramError::Custom(ERR_UNAUTHORIZED_REGISTRAR));
        }
        let rk = registrar.key().as_slice();
        if rk != &cfg[40..72] && rk != &cfg[72..104] && rk != &cfg[104..136] {
            return Err(ProgramError::Custom(ERR_UNAUTHORIZED_REGISTRAR));
        }
    }

    // 3. Verify Meteora LbPair matches vault_pda and detect exact pool orientation (`is_token_x`)
    if lb_pair.key() != &vault_lb_pair || !lb_pair.is_owned_by(&METEORA_DLMM_PROGRAM_ID) {
        return Err(ProgramError::Custom(ERR_INVALID_LB_PAIR));
    }
    let is_token_x: u8 = {
        let lp = lb_pair.try_borrow_data()?;
        if lp.len() < 152 || lp[0..8] != LB_PAIR_DISC {
            return Err(ProgramError::Custom(ERR_INVALID_LB_PAIR));
        }
        let tok_x = &lp[88..120];
        let tok_y = &lp[120..152];
        if tok_x == &vault_token_mint && tok_y == &WSOL_MINT_ID {
            1
        } else if tok_y == &vault_token_mint && tok_x == &WSOL_MINT_ID {
            0
        } else {
            return Err(ProgramError::Custom(ERR_INVALID_LB_PAIR));
        }
    };

    // 4. Verify VaultSpecPDA is strictly uninitialized (pre-funded lamport DoS safe!)
    let (expected_spec, bump) =
        find_program_address(&[b"spec", vault_pda.key().as_ref()], program_id);
    if vault_spec_pda.key() != &expected_spec {
        return Err(ProgramError::InvalidSeeds);
    }
    if vault_spec_pda.data_len() > 0 || !vault_spec_pda.is_owned_by(&SYSTEM_PROGRAM_ID) {
        return Err(ProgramError::AccountAlreadyInitialized);
    }

    // 5. Allocate VaultSpecPDA (Transfer shortfall + Allocate + Assign)
    let bump_slice = [bump];
    let seeds = [
        Seed::from(b"spec".as_slice()),
        Seed::from(vault_pda.key().as_ref()),
        Seed::from(&bump_slice[..]),
    ];
    let signer = [Signer::from(&seeds)];
    create_pda_account(payer, vault_spec_pda, SPEC_PDA_SIZE, program_id, &signer)?;

    let now_ts = Clock::get()?.unix_timestamp;
    let mut sd = vault_spec_pda.try_borrow_mut_data()?;
    sd[0..8].copy_from_slice(&SPEC_PDA_DISC);
    sd[8..40].copy_from_slice(vault_pda.key());
    sd[40..72].copy_from_slice(&vault_owner);
    sd[72..104].copy_from_slice(&vault_lb_pair);
    sd[104..152].copy_from_slice(zap_spec_48);
    sd[152..154].copy_from_slice(&trigger_drift_bins.to_le_bytes());
    sd[154..158].copy_from_slice(&cooldown_sec.to_le_bytes());
    sd[158..160].copy_from_slice(&max_slippage_bps.to_le_bytes());
    sd[160..164].copy_from_slice(&cost_basis_bin.to_le_bytes());
    sd[164..168].copy_from_slice(&initial_center_bin.to_le_bytes());
    sd[168..176].copy_from_slice(&now_ts.to_le_bytes());
    sd[176] = is_token_x;
    sd[177] = bump;
    sd[184..216].copy_from_slice(payer.key());
    Ok(())
}

/// Ix 2: CloseVaultSpec (Zero-Leak Rent Reclaim for Closed Vaults or Owner Opt-Out)
/// Accounts:
///   0: caller (S — ANY wallet once `vault_pda` is closed on-chain, OR `vault.owner` at any time)
///   1: vault_spec_pda (W, ["spec", vault_pda])
///   2: vault_pda (matches `sd[8..40]`)
///   3: rent_dest (W — MUST strictly equal `sd[184..216]` (`rent_payer`) so GC bots cannot redirect rent!)
fn ix_close_vault_spec(program_id: &Pubkey, accounts: &[AccountInfo]) -> ProgramResult {
    if accounts.len() < 4 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let caller = &accounts[0];
    let vault_spec_pda = &accounts[1];
    let vault_pda = &accounts[2];
    let rent_dest = &accounts[3];

    if !caller.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if !vault_spec_pda.is_owned_by(program_id) || !vault_spec_pda.is_writable() || !rent_dest.is_writable() {
        return Err(ProgramError::InvalidAccountData);
    }
    if rent_dest.key() == vault_spec_pda.key() {
        return Err(ProgramError::InvalidArgument);
    }

    let (expected_spec, _) =
        find_program_address(&[b"spec", vault_pda.key().as_ref()], program_id);
    if vault_spec_pda.key() != &expected_spec {
        return Err(ProgramError::InvalidSeeds);
    }

    let (vault_owner, rent_payer) = {
        let sd = vault_spec_pda.try_borrow_data()?;
        if sd.len() < SPEC_PDA_SIZE || sd[0..8] != SPEC_PDA_DISC {
            return Err(ProgramError::InvalidAccountData);
        }
        if &sd[8..40] != vault_pda.key() {
            return Err(ProgramError::Custom(ERR_INVALID_VAULT_STATE));
        }
        let mut o = [0u8; 32];
        let mut rp = [0u8; 32];
        o.copy_from_slice(&sd[40..72]);
        rp.copy_from_slice(&sd[184..216]);
        (o, rp)
    };

    // Rent ALWAYS returns strictly to the original `rent_payer` (prevents rent theft by GC callers or hijackers)
    if rent_dest.key() != &rent_payer {
        return Err(ProgramError::Custom(ERR_UNAUTHORIZED_CLOSE_SPEC));
    }

    // Vault is closed if:
    // - System-owned with 0 data (immune to dust-lamport GC DoS after runtime close!), OR
    // - ZAPPOS01-owned with `status == 2 (CLOSED)` OR zeroed in-place in same tx (`lamports == 0 && disc == 0`)
    let vault_is_closed = if vault_pda.is_owned_by(&SYSTEM_PROGRAM_ID) {
        vault_pda.data_len() == 0
    } else if vault_pda.is_owned_by(&ZAPPOS01_PROGRAM_ID) {
        let vd = vault_pda.try_borrow_data()?;
        (vd.len() >= 144 && vd[0..8] == POS_DISC && vd[138] == 2)
            || (vault_pda.lamports() == 0 && vd.len() >= 8 && vd[0..8] == [0u8; 8])
    } else {
        false
    };

    if !vault_is_closed && caller.key() != &vault_owner {
        return Err(ProgramError::Custom(ERR_UNAUTHORIZED_CLOSE_SPEC));
    }

    // Zero data completely before closing to prevent same-tx revival attacks
    {
        let mut sd = vault_spec_pda.try_borrow_mut_data()?;
        for b in sd.iter_mut() {
            *b = 0;
        }
    }
    let lamports = vault_spec_pda.lamports();
    unsafe {
        *rent_dest.borrow_mut_lamports_unchecked() = rent_dest
            .lamports()
            .checked_add(lamports)
            .ok_or(ProgramError::ArithmeticOverflow)?;
        *vault_spec_pda.borrow_mut_lamports_unchecked() = 0;
    }
    vault_spec_pda.close()
}

fn invoke_zappos_meteora_cpi(
    zappos_program: &AccountInfo,
    crank_signer: &AccountInfo,
    zappos_config_pda: &AccountInfo,
    vault_pda: &AccountInfo,
    meteora_program: &AccountInfo,
    meteora_cpi_accs: &[AccountInfo],
    meteora_ix_data: &[u8],
    crank_signer_bump: u8,
) -> ProgramResult {
    let total_accs = 4 + meteora_cpi_accs.len();
    if total_accs > MAX_ZAPPOS_CPI_ACCOUNTS || meteora_ix_data.len() + 1 > MAX_METEORA_IX_DATA {
        return Err(ProgramError::InvalidInstructionData);
    }

    // ZAPPOS01 Ix 3 (MeteoraCpi) wire format: [3u8, meteora_ix_data...]
    let mut cpi_data = [0u8; MAX_METEORA_IX_DATA];
    cpi_data[0] = 3;
    cpi_data[1..1 + meteora_ix_data.len()].copy_from_slice(meteora_ix_data);

    let mut metas: [AccountMeta; MAX_ZAPPOS_CPI_ACCOUNTS] =
        core::array::from_fn(|_| AccountMeta::readonly(&SYSTEM_PROGRAM_ID));
    let mut infos: [&AccountInfo; MAX_ZAPPOS_CPI_ACCOUNTS] = [crank_signer; MAX_ZAPPOS_CPI_ACCOUNTS];

    metas[0] = AccountMeta::readonly_signer(crank_signer.key());
    infos[0] = crank_signer;
    metas[1] = AccountMeta::readonly(zappos_config_pda.key());
    infos[1] = zappos_config_pda;
    metas[2] = AccountMeta::writable(vault_pda.key());
    infos[2] = vault_pda;
    metas[3] = AccountMeta::readonly(meteora_program.key());
    infos[3] = meteora_program;

    for (i, acc) in meteora_cpi_accs.iter().enumerate() {
        metas[4 + i] = AccountMeta {
            pubkey: acc.key(),
            is_writable: acc.is_writable(),
            is_signer: acc.is_signer(),
        };
        infos[4 + i] = acc;
    }

    let ix = Instruction {
        program_id: zappos_program.key(),
        accounts: &metas[..total_accs],
        data: &cpi_data[..1 + meteora_ix_data.len()],
    };
    let bump_slice = [crank_signer_bump];
    let seeds = [
        Seed::from(b"crank_signer".as_slice()),
        Seed::from(&bump_slice[..]),
    ];
    let signer = Signer::from(&seeds);
    slice_invoke_signed(&ix, &infos[..total_accs], &[signer])
}

/// Ix 1: PermissionlessCrank (ZERO KEEPER WHITELIST — ANY Solana wallet can crank!)
/// Atomically executes optional `RemoveLiquidity` + MANDATORY rule-verified `AddLiquidityByStrategy`
/// (and optional 2nd `AddLiquidityByStrategy` in `side_mode == 4` for `askShape != bidShape` mixed vaults!)
/// through `ZAPPOS01::Ix 3 (MeteoraCpi)` using `crank_signer = PDA(["crank_signer"], ZAPCRANK01)`.
///
/// Data (after tag byte 1):
///   [0]:     side_mode (1 = ASK, 2 = BID, 3 = DUAL, 4 = SPLIT_DUAL [Add1=ASK, Add2=BID])
///   [1]:     remove_acc_count (u8, 0 if no remove step)
///   [2]:     add1_acc_count (u8, >= 10)
///   [3..5]:  remove_data_len (u16 LE, 0 if no remove step)
///   [5..7]:  add1_data_len (u16 LE, >= 105)
///   [7..9]:  add2_data_len (u16 LE, 0 unless side_mode == 4 where >= 105)
///   [9 .. 9+remove_data_len]: remove_meteora_ix_data
///   [.. +add1_data_len]:      add1_meteora_ix_data
///   [.. +add2_data_len]:      add2_meteora_ix_data
///
/// Accounts:
///   0: cranker (S — ANY wallet on Solana!)
///   1: vault_spec_pda (W, ["spec", vault_pda])
///   2: crank_signer (["crank_signer"], signed via invoke_signed as ZAPPOS01 Config.keeper_2)
///   3: zappos_program (BFsp8HhY...)
///   4: zappos_config_pda (["cfg"] on ZAPPOS01)
///   5: vault_pda (W, ZAPPOS01 PDA)
///   6: lb_pair (Meteora LbPair matching spec.lb_pair)
///   7: meteora_program (LBUZKhRx...)
///   8 .. 8+remove_acc_count: Meteora accounts for Remove CPI
///   8+remove_acc_count .. 8+remove_acc_count+add1_acc_count: Meteora accounts for Add1 CPI
///   8+remove_acc_count+add1_acc_count .. N: Meteora accounts for Add2 CPI (only if side_mode == 4)
fn ix_permissionless_crank(
    program_id: &Pubkey,
    accounts: &[AccountInfo],
    rest: &[u8],
) -> ProgramResult {
    if accounts.len() < 18 || rest.len() < 9 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let cranker = &accounts[0];
    let vault_spec_pda = &accounts[1];
    let crank_signer = &accounts[2];
    let zappos_program = &accounts[3];
    let zappos_config_pda = &accounts[4];
    let vault_pda = &accounts[5];
    let lb_pair = &accounts[6];
    let meteora_program = &accounts[7];

    if !cranker.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if zappos_program.key() != &ZAPPOS01_PROGRAM_ID
        || meteora_program.key() != &METEORA_DLMM_PROGRAM_ID
    {
        return Err(ProgramError::IncorrectProgramId);
    }

    let (expected_crank_signer, crank_signer_bump) =
        find_program_address(&[b"crank_signer"], program_id);
    if crank_signer.key() != &expected_crank_signer {
        return Err(ProgramError::InvalidSeeds);
    }

    // 1. Parse instruction payload slices
    let side_mode = rest[0];
    if side_mode < 1 || side_mode > 4 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let remove_acc_count = rest[1] as usize;
    let add1_acc_count = rest[2] as usize;
    let remove_data_len = read_u16(rest, 3) as usize;
    let add1_data_len = read_u16(rest, 5) as usize;
    let add2_data_len = read_u16(rest, 7) as usize;

    if add1_acc_count < 10 || add1_data_len < 105 {
        return Err(ProgramError::InvalidInstructionData);
    }
    if side_mode == 4 {
        if add2_data_len < 105 {
            return Err(ProgramError::InvalidInstructionData);
        }
    } else if add2_data_len != 0 {
        return Err(ProgramError::InvalidInstructionData);
    }

    let total_data_len = 9usize
        .checked_add(remove_data_len)
        .and_then(|v| v.checked_add(add1_data_len))
        .and_then(|v| v.checked_add(add2_data_len))
        .ok_or(ProgramError::InvalidInstructionData)?;
    if rest.len() < total_data_len {
        return Err(ProgramError::InvalidInstructionData);
    }

    let add1_start = 8usize
        .checked_add(remove_acc_count)
        .ok_or(ProgramError::InvalidInstructionData)?;
    let add2_start = add1_start
        .checked_add(add1_acc_count)
        .ok_or(ProgramError::InvalidInstructionData)?;
    if accounts.len() < add2_start {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    if side_mode == 4 {
        if accounts.len() < add2_start + 10 {
            return Err(ProgramError::NotEnoughAccountKeys);
        }
    } else if accounts.len() != add2_start {
        return Err(ProgramError::InvalidInstructionData);
    }

    let remove_data = &rest[9..9 + remove_data_len];
    let add1_data = &rest[9 + remove_data_len..9 + remove_data_len + add1_data_len];
    let add2_data = &rest[9 + remove_data_len + add1_data_len..total_data_len];
    let remove_accs = &accounts[8..add1_start];
    let add1_accs = &accounts[add1_start..add2_start];
    let add2_accs = &accounts[add2_start..];

    // 2. Verify ZAPPOS01 vault_pda is OPEN & unlocked (`owner_locked == 0`), and extract `vault_position`
    if !vault_pda.is_owned_by(&ZAPPOS01_PROGRAM_ID) {
        return Err(ProgramError::Custom(ERR_INVALID_VAULT_STATE));
    }
    let vault_position: Pubkey = {
        let vd = vault_pda.try_borrow_data()?;
        if vd.len() < 144 || vd[0..8] != POS_DISC || vd[138] != 1 || vd[139] != 0 {
            return Err(ProgramError::Custom(ERR_INVALID_VAULT_STATE));
        }
        let mut p = [0u8; 32];
        p.copy_from_slice(&vd[40..72]);
        p
    };

    // 3. Verify VaultSpecPDA & read immutable ZAPSPEC1 rules
    if !vault_spec_pda.is_owned_by(program_id) {
        return Err(ProgramError::IllegalOwner);
    }
    let (expected_spec, _) =
        find_program_address(&[b"spec", vault_pda.key().as_ref()], program_id);
    if vault_spec_pda.key() != &expected_spec {
        return Err(ProgramError::InvalidSeeds);
    }

    let (
        spec_lb_pair,
        zap_spec_48,
        trigger_drift_bins,
        cooldown_sec,
        max_slippage_bps,
        cost_basis_bin,
        last_center_bin,
        last_rebalance_ts,
        is_token_x,
    ) = {
        let sd = vault_spec_pda.try_borrow_data()?;
        if sd.len() < SPEC_PDA_SIZE || sd[0..8] != SPEC_PDA_DISC {
            return Err(ProgramError::InvalidAccountData);
        }
        if &sd[8..40] != vault_pda.key() {
            return Err(ProgramError::Custom(ERR_INVALID_VAULT_STATE));
        }
        let mut lp = [0u8; 32];
        lp.copy_from_slice(&sd[72..104]);
        let mut zs = [0u8; 48];
        zs.copy_from_slice(&sd[104..152]);
        (
            lp,
            zs,
            read_u16(&sd, 152),
            read_u32(&sd, 154),
            read_u16(&sd, 158),
            read_i32(&sd, 160),
            read_i32(&sd, 164),
            read_i64(&sd, 168),
            sd[176] == 1,
        )
    };

    // 4. Verify live Meteora LbPair and read `active_id`, `bin_step`, `token_x_mint`, `token_y_mint`
    if lb_pair.key() != &spec_lb_pair || !lb_pair.is_owned_by(&METEORA_DLMM_PROGRAM_ID) {
        return Err(ProgramError::Custom(ERR_INVALID_LB_PAIR));
    }
    let (active_id, bin_step, lb_token_x_mint, lb_token_y_mint) = {
        let lp = lb_pair.try_borrow_data()?;
        if lp.len() < 152 || lp[0..8] != LB_PAIR_DISC {
            return Err(ProgramError::Custom(ERR_INVALID_LB_PAIR));
        }
        let mut mx = [0u8; 32];
        let mut my = [0u8; 32];
        mx.copy_from_slice(&lp[88..120]);
        my.copy_from_slice(&lp[120..152]);
        (read_i32(&lp, 76), read_u16(&lp, 80), mx, my)
    };
    if bin_step == 0 {
        return Err(ProgramError::Custom(ERR_INVALID_LB_PAIR));
    }

    // 5. Verify live Meteora PositionV2 (69-bin envelope bounds!)
    let pos_acc = &add1_accs[0];
    if pos_acc.key() != &vault_position
        || add1_accs[1].key() != &spec_lb_pair
        || !pos_acc.is_owned_by(&METEORA_DLMM_PROGRAM_ID)
    {
        return Err(ProgramError::Custom(ERR_INVALID_POSITION_ACCOUNT));
    }
    let (pos_lower, pos_upper) = {
        let pd = pos_acc.try_borrow_data()?;
        if pd.len() < 7944
            || pd[0..8] != POSITION_V2_DISC
            || &pd[8..40] != &spec_lb_pair
            || &pd[40..72] != vault_pda.key()
        {
            return Err(ProgramError::Custom(ERR_INVALID_POSITION_ACCOUNT));
        }
        let lo = read_i32(&pd, 7912);
        let hi = read_i32(&pd, 7916);
        if lo > hi {
            return Err(ProgramError::Custom(ERR_INVALID_POSITION_ACCOUNT));
        }
        (lo, hi)
    };

    // 6. Enforce Drift Threshold & Cooldown Timer (anti-grief churning!)
    let now_ts = Clock::get()?.unix_timestamp;
    let drift_bins = (active_id as i64 - last_center_bin as i64).unsigned_abs();
    if drift_bins < trigger_drift_bins as u64 {
        return Err(ProgramError::Custom(ERR_DRIFT_NOT_MET));
    }
    if now_ts.saturating_sub(last_rebalance_ts) < cooldown_sec as i64 {
        return Err(ProgramError::Custom(ERR_COOLDOWN_NOT_MET));
    }

    // 7. Verify Canonical Vault ATAs (`user_token_x` @ idx 3, `user_token_y` @ idx 4) & cross-leg consistency
    let vault_ata_x = &add1_accs[3];
    let vault_ata_y = &add1_accs[4];
    let pre_x = verify_canonical_vault_ata_and_read_amount(vault_ata_x, vault_pda.key(), &lb_token_x_mint)?;
    let pre_y = verify_canonical_vault_ata_and_read_amount(vault_ata_y, vault_pda.key(), &lb_token_y_mint)?;

    if remove_data_len > 0 {
        if remove_data_len < 8 || remove_acc_count < 10 {
            return Err(ProgramError::InvalidInstructionData);
        }
        if remove_accs[0].key() != &vault_position
            || remove_accs[1].key() != &spec_lb_pair
            || remove_accs[3].key() != vault_ata_x.key()
            || remove_accs[4].key() != vault_ata_y.key()
        {
            return Err(ProgramError::Custom(ERR_INVALID_VAULT_ATA));
        }
        let rem_disc = &remove_data[0..8];
        if rem_disc != DISC_REMOVE_RANGE_V1
            && rem_disc != DISC_REMOVE_RANGE_V2
            && rem_disc != DISC_REMOVE_ALL
        {
            return Err(ProgramError::Custom(ERR_DISALLOWED_METEORA_IX));
        }
    }
    if side_mode == 4 {
        if add2_accs[0].key() != &vault_position
            || add2_accs[1].key() != &spec_lb_pair
            || add2_accs[3].key() != vault_ata_x.key()
            || add2_accs[4].key() != vault_ata_y.key()
        {
            return Err(ProgramError::Custom(ERR_INVALID_VAULT_ATA));
        }
    }

    // 8. Validate AddLiquidity payloads against exact PositionV2-clamped ZAPSPEC1 math BEFORE executing Remove!
    let cost_floor_locked = (zap_spec_48[22] & 1) != 0;
    let (target1, add1_x, add1_y, target2_opt, add2_x, add2_y) = if side_mode == 4 {
        let t_ask = compute_clamped_side_range(
            &zap_spec_48,
            is_token_x,
            active_id,
            cost_basis_bin,
            pos_lower,
            pos_upper,
            1,
        )?;
        let t_bid = compute_clamped_side_range(
            &zap_spec_48,
            is_token_x,
            active_id,
            cost_basis_bin,
            pos_lower,
            pos_upper,
            2,
        )?;
        let (ax1, ay1) = verify_add_liquidity_payload(
            add1_data,
            t_ask,
            active_id,
            bin_step,
            max_slippage_bps,
            is_token_x,
            cost_floor_locked,
            cost_basis_bin,
            true,
        )?;
        let (ax2, ay2) = verify_add_liquidity_payload(
            add2_data,
            t_bid,
            active_id,
            bin_step,
            max_slippage_bps,
            is_token_x,
            cost_floor_locked,
            cost_basis_bin,
            false,
        )?;
        // H-4 pre-check before Remove CPI: zero cross-side injection on SPLIT_DUAL!
        let ix1_bid = if is_token_x { ay1 } else { ax1 };
        let ix2_ask = if is_token_x { ax2 } else { ay2 };
        if ix1_bid != 0 || ix2_ask != 0 {
            return Err(ProgramError::Custom(ERR_COST_FLOOR_VIOLATION));
        }
        (t_ask, ax1, ay1, Some(t_bid), ax2, ay2)
    } else {
        let t1 = compute_clamped_side_range(
            &zap_spec_48,
            is_token_x,
            active_id,
            cost_basis_bin,
            pos_lower,
            pos_upper,
            side_mode,
        )?;
        let (ax1, ay1) = verify_add_liquidity_payload(
            add1_data,
            t1,
            active_id,
            bin_step,
            max_slippage_bps,
            is_token_x,
            cost_floor_locked,
            cost_basis_bin,
            side_mode == 1 || side_mode == 3,
        )?;
        // H-4 pre-check before Remove CPI: zero cross-side token injection on single-sided ASK/BID!
        if side_mode == 1 {
            let ix_bid = if is_token_x { ay1 } else { ax1 };
            if ix_bid != 0 {
                return Err(ProgramError::Custom(ERR_SIDE_DISABLED_IN_SPEC));
            }
        } else if side_mode == 2 {
            let ix_ask = if is_token_x { ax1 } else { ay1 };
            if ix_ask != 0 {
                return Err(ProgramError::Custom(ERR_COST_FLOOR_VIOLATION));
            }
        }
        (t1, ax1, ay1, None, 0u64, 0u64)
    };

    // 9. Execute Optional Remove CPI first (strictly RemoveRange/RemoveAll — NEVER ClosePosition!)
    if remove_data_len > 0 {
        invoke_zappos_meteora_cpi(
            zappos_program,
            crank_signer,
            zappos_config_pda,
            vault_pda,
            meteora_program,
            remove_accs,
            remove_data,
            crank_signer_bump,
        )?;
    }

    // 9b. Anti-Suppression Check (H-2 & P2-H2): Verify PositionV2 has ZERO un-removed liquidity shares
    // remaining on the rebalanced side(s) — AND block dust-on-empty-side cooldown hijacks when the
    // opposite side still has active PositionV2 shares AND a valid clamped target range!
    {
        let pd = pos_acc.try_borrow_data()?;
        let raw_span = (pos_upper as i64) - (pos_lower as i64) + 1;
        let bin_count = if raw_span <= 0 {
            0usize
        } else {
            core::cmp::min(70usize, raw_span as usize)
        };
        let mut has_opposite_shares = false;
        for i in 0..bin_count {
            let off = 72 + i * 16;
            if pd[off..off + 16] == [0u8; 16] {
                continue;
            }
            let bin_id = pos_lower.saturating_add(i as i32);
            match side_mode {
                3 | 4 => return Err(ProgramError::Custom(ERR_UNREMOVED_LIQUIDITY_GRIEF)),
                1 => {
                    let is_ask_bin = if is_token_x {
                        bin_id > active_id
                    } else {
                        bin_id < active_id
                    };
                    if is_ask_bin {
                        return Err(ProgramError::Custom(ERR_UNREMOVED_LIQUIDITY_GRIEF));
                    } else {
                        has_opposite_shares = true;
                    }
                }
                2 => {
                    let is_bid_bin = if is_token_x {
                        bin_id < active_id
                    } else {
                        bin_id > active_id
                    };
                    if is_bid_bin {
                        return Err(ProgramError::Custom(ERR_UNREMOVED_LIQUIDITY_GRIEF));
                    } else {
                        has_opposite_shares = true;
                    }
                }
                _ => return Err(ProgramError::InvalidInstructionData),
            }
        }
        if has_opposite_shares {
            let opp_side = if side_mode == 1 { 2u8 } else { 1u8 };
            if compute_clamped_side_range(
                &zap_spec_48,
                is_token_x,
                active_id,
                cost_basis_bin,
                pos_lower,
                pos_upper,
                opp_side,
            )
            .is_ok()
            {
                return Err(ProgramError::Custom(ERR_UNREMOVED_LIQUIDITY_GRIEF));
            }
        }
    }

    // 10. Anti-Grief Post-Remove Balance Verification (blocks RemoveAll + Add(0, 1), cross-side injection, & stranding!)
    let post_x = verify_canonical_vault_ata_and_read_amount(vault_ata_x, vault_pda.key(), &lb_token_x_mint)?;
    let post_y = verify_canonical_vault_ata_and_read_amount(vault_ata_y, vault_pda.key(), &lb_token_y_mint)?;
    let removed_x = post_x.saturating_sub(pre_x);
    let removed_y = post_y.saturating_sub(pre_y);

    let post_ask = if is_token_x { post_x } else { post_y };
    let post_bid = if is_token_x { post_y } else { post_x };
    let removed_ask = if is_token_x { removed_x } else { removed_y };
    let removed_bid = if is_token_x { removed_y } else { removed_x };
    let ask_enabled = zap_spec_48[16] != 0;
    let bid_enabled = zap_spec_48[21] != 0;

    match side_mode {
        1 => {
            // ASK-only rebalance: must deploy >= 98% of post_ask, and MUST NOT inject BID tokens (H-4)!
            let ix_ask = if is_token_x { add1_x } else { add1_y };
            let ix_bid = if is_token_x { add1_y } else { add1_x };
            if ix_bid != 0 {
                return Err(ProgramError::Custom(ERR_SIDE_DISABLED_IN_SPEC));
            }
            if post_ask == 0 || ix_ask < min_required_deploy(post_ask) {
                return Err(ProgramError::Custom(ERR_INSUFFICIENT_LIQUIDITY_DEPLOYED));
            }
            // H-3: Unconditionally block removing BID funds whenever BID is enabled in spec!
            if remove_data_len > 0 && removed_bid > 0 && bid_enabled {
                return Err(ProgramError::Custom(ERR_STRANDED_LIQUIDITY_GRIEF));
            }
        }
        2 => {
            // BID-only rebalance: must deploy >= 98% of post_bid, and MUST NOT inject ASK tokens below cost floor (H-4)!
            let ix_bid = if is_token_x { add1_y } else { add1_x };
            let ix_ask = if is_token_x { add1_x } else { add1_y };
            if ix_ask != 0 {
                return Err(ProgramError::Custom(ERR_COST_FLOOR_VIOLATION));
            }
            if post_bid == 0 || ix_bid < min_required_deploy(post_bid) {
                return Err(ProgramError::Custom(ERR_INSUFFICIENT_LIQUIDITY_DEPLOYED));
            }
            // H-3: Unconditionally block removing parked ASK funds whenever ASK is enabled in spec!
            if remove_data_len > 0 && removed_ask > 0 && ask_enabled {
                return Err(ProgramError::Custom(ERR_STRANDED_LIQUIDITY_GRIEF));
            }
        }
        3 => {
            // DUAL single-ix straddle: must deploy >= 98% of every deployable side, and non-zero total!
            let can_x = target1.max_bin >= active_id;
            let can_y = target1.min_bin <= active_id;
            if add1_x == 0 && add1_y == 0 {
                return Err(ProgramError::Custom(ERR_INSUFFICIENT_LIQUIDITY_DEPLOYED));
            }
            if can_x && post_x > 0 && add1_x < min_required_deploy(post_x) {
                return Err(ProgramError::Custom(ERR_INSUFFICIENT_LIQUIDITY_DEPLOYED));
            }
            if can_y && post_y > 0 && add1_y < min_required_deploy(post_y) {
                return Err(ProgramError::Custom(ERR_INSUFFICIENT_LIQUIDITY_DEPLOYED));
            }
            if remove_data_len > 0 && ((removed_x > 0 && !can_x) || (removed_y > 0 && !can_y)) {
                return Err(ProgramError::Custom(ERR_STRANDED_LIQUIDITY_GRIEF));
            }
        }
        4 => {
            // SPLIT_DUAL atomic ASK + BID: must deploy >= 98% of BOTH post_ask and post_bid, with 0 cross-side injection!
            let _ = target2_opt;
            let ix1_ask = if is_token_x { add1_x } else { add1_y };
            let ix1_bid = if is_token_x { add1_y } else { add1_x };
            let ix2_bid = if is_token_x { add2_y } else { add2_x };
            let ix2_ask = if is_token_x { add2_x } else { add2_y };
            if ix1_bid != 0 || ix2_ask != 0 {
                return Err(ProgramError::Custom(ERR_COST_FLOOR_VIOLATION));
            }
            if post_ask == 0
                || ix1_ask < min_required_deploy(post_ask)
                || post_bid == 0
                || ix2_bid < min_required_deploy(post_bid)
            {
                return Err(ProgramError::Custom(ERR_INSUFFICIENT_LIQUIDITY_DEPLOYED));
            }
        }
        _ => return Err(ProgramError::InvalidInstructionData),
    }

    // 11. Execute Mandatory Rule-Verified AddLiquidity CPI(s) via ZAPPOS01::Ix 3 (MeteoraCpi)!
    invoke_zappos_meteora_cpi(
        zappos_program,
        crank_signer,
        zappos_config_pda,
        vault_pda,
        meteora_program,
        add1_accs,
        add1_data,
        crank_signer_bump,
    )?;
    if side_mode == 4 {
        invoke_zappos_meteora_cpi(
            zappos_program,
            crank_signer,
            zappos_config_pda,
            vault_pda,
            meteora_program,
            add2_accs,
            add2_data,
            crank_signer_bump,
        )?;
    }

    // 11b. Post-Add Actual Deployed Delta Verification (H-1): Re-read canonical vault ATAs AFTER
    // Meteora CPI(s) to guarantee >= 98% of funds actually left the vault ATAs into Meteora bins!
    let final_x = verify_canonical_vault_ata_and_read_amount(vault_ata_x, vault_pda.key(), &lb_token_x_mint)?;
    let final_y = verify_canonical_vault_ata_and_read_amount(vault_ata_y, vault_pda.key(), &lb_token_y_mint)?;
    let deployed_x = post_x.saturating_sub(final_x);
    let deployed_y = post_y.saturating_sub(final_y);
    let deployed_ask = if is_token_x { deployed_x } else { deployed_y };
    let deployed_bid = if is_token_x { deployed_y } else { deployed_x };

    match side_mode {
        1 => {
            if deployed_ask < min_required_deploy(post_ask) {
                return Err(ProgramError::Custom(ERR_INSUFFICIENT_LIQUIDITY_DEPLOYED));
            }
        }
        2 => {
            if deployed_bid < min_required_deploy(post_bid) {
                return Err(ProgramError::Custom(ERR_INSUFFICIENT_LIQUIDITY_DEPLOYED));
            }
        }
        3 => {
            let can_x = target1.max_bin >= active_id;
            let can_y = target1.min_bin <= active_id;
            if deployed_x == 0 && deployed_y == 0 {
                return Err(ProgramError::Custom(ERR_INSUFFICIENT_LIQUIDITY_DEPLOYED));
            }
            if can_x && post_x > 0 && deployed_x < min_required_deploy(post_x) {
                return Err(ProgramError::Custom(ERR_INSUFFICIENT_LIQUIDITY_DEPLOYED));
            }
            if can_y && post_y > 0 && deployed_y < min_required_deploy(post_y) {
                return Err(ProgramError::Custom(ERR_INSUFFICIENT_LIQUIDITY_DEPLOYED));
            }
        }
        4 => {
            if deployed_ask < min_required_deploy(post_ask)
                || deployed_bid < min_required_deploy(post_bid)
            {
                return Err(ProgramError::Custom(ERR_INSUFFICIENT_LIQUIDITY_DEPLOYED));
            }
        }
        _ => return Err(ProgramError::InvalidInstructionData),
    }

    // 12. Commit updated rebalance state (`last_center_bin = active_id`, `last_rebalance_ts = now`)
    {
        let mut sd = vault_spec_pda.try_borrow_mut_data()?;
        sd[164..168].copy_from_slice(&active_id.to_le_bytes());
        sd[168..176].copy_from_slice(&now_ts.to_le_bytes());
    }

    Ok(())
}
