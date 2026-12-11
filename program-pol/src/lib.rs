#![no_std]
#![allow(unexpected_cfgs)]

//! ZapLabs Autonomous Repricing LP (`ZAPPOL01`), Pinocchio, compiled for `sBPFv3` (`--arch v3`).
//!
//! Protocol-owned liquidity in one Meteora DLMM position that nobody controls:
//! - No admin key, no config account, no principal-withdrawal instruction. The parameters are fixed at
//!   genesis (`Ix 0`) and no instruction rewrites them.
//! - Four instructions: `Ix 0 InitPolPool`, `Ix 1 ObserveOracle`, `Ix 2 CrankReprice`, `Ix 3 CompoundFees`.
//!   `Ix 1..3` take no signer at all: anyone can call them.
//! - v1.1 rolling: when the EWMA target no longer fits the current 69-bin position, `CrankReprice` closes it
//!   and opens a fresh one centred on the EWMA (`initialize_position_pda`, base = this program's PDA
//!   `["zappol_base", pool, epoch]`), so the pool can follow the price any distance. The position rent goes
//!   from the closed position into the rent vault PDA `["zappol_rent", pool]` (system-owned, no data) and
//!   straight back out of it into the new position: nobody fronts or receives lamports.
//! - The program builds every Meteora instruction itself (discriminator, amounts, bins, strategy). A caller
//!   supplies accounts only, and each one is pinned: the pool PDA re-derived from its stored bump, the LbPair
//!   and position equal to the stored keys, the token accounts equal to the pool's canonical ATAs, the
//!   reserves equal to the ones recorded in the LbPair, the mints equal to the LbPair's mints, the token
//!   programs equal to each mint's owner, and the CPI target equal to the Meteora DLMM program id.
//! - Token movement happens only inside Meteora `add/remove_liquidity` and `claim_fee`, between the pool's
//!   ATAs and the LbPair reserves. The program itself issues no token or lamport transfer except the
//!   rent-shortfall transfer from the payer when `Ix 0` creates the pool account. Lamports otherwise move
//!   only inside Meteora `close_position2` (position -> rent vault) and `initialize_position_pda`
//!   (rent vault -> new position).
//!
//! Pure decision logic sits in the `pure` section below (no accounts, `u32` error codes) so it can be
//! extracted verbatim for the Rust-vs-Lean differential test (`formal/diff`) and modelled in
//! `formal/ZapLabs/PolAutonomous.lean`.

use pinocchio::{
    account_info::AccountInfo,
    cpi::slice_invoke_signed,
    entrypoint,
    instruction::{AccountMeta, Instruction, Seed, Signer},
    program_error::ProgramError,
    pubkey::{create_program_address, find_program_address, Pubkey},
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

// ---------------------------------------------------------------------------------------------------------
// Constants
// ---------------------------------------------------------------------------------------------------------

pub const POL_DISC: [u8; 8] = *b"ZAPPOL01";
pub const POOL_SEED: &[u8] = b"zappol";
/// v1.1: base signer of rolled positions, `["zappol_base", pool, epoch u32 le]`.
pub const BASE_SEED: &[u8] = b"zappol_base";
/// v1.1: rent vault, `["zappol_rent", pool]`: receives a closed position's rent and pays the next one.
pub const RENT_VAULT_SEED: &[u8] = b"zappol_rent";
pub const BIN_ARRAY_DISC: [u8; 8] = [92, 142, 92, 220, 5, 148, 70, 181];
pub const LB_PAIR_DISC: [u8; 8] = [0x21, 0x0b, 0x31, 0x62, 0xb5, 0x65, 0xb1, 0x0d];
pub const POSITION_V2_DISC: [u8; 8] = [117, 176, 212, 199, 245, 180, 133, 182];

/// Meteora DLMM: LBUZKhRxPF3XUpBCjp4YzTKgLccjZhTSDM9YuVaPwxo
pub const METEORA_DLMM_PROGRAM_ID: Pubkey = [
    4, 233, 225, 47, 188, 132, 232, 38, 201, 50, 204, 233, 226, 100, 12, 206, 21, 89, 12, 28, 98,
    115, 176, 146, 87, 8, 186, 59, 133, 32, 176, 188,
];
/// Meteora DLMM event authority PDA(["__event_authority"]): D1ZN9Wj1fRSUQfCjhvnu1hqDMT7hzjzBBpi12nVniYD6
pub const METEORA_EVENT_AUTHORITY: Pubkey = [
    178, 112, 214, 127, 169, 140, 81, 207, 2, 19, 5, 19, 88, 150, 43, 175, 53, 116, 43, 237, 89,
    201, 217, 68, 94, 156, 13, 12, 133, 199, 205, 145,
];
/// SPL Memo: MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr
pub const MEMO_PROGRAM_ID: Pubkey = [
    5, 74, 83, 90, 153, 41, 33, 6, 77, 36, 232, 113, 96, 218, 56, 124, 124, 53, 181, 221, 188, 146,
    187, 129, 228, 31, 168, 64, 65, 5, 68, 141,
];
/// Rent sysvar: SysvarRent111111111111111111111111111111111
pub const RENT_SYSVAR_ID: Pubkey = [
    6, 167, 213, 23, 25, 44, 92, 81, 33, 140, 201, 76, 61, 74, 241, 127, 88, 218, 238, 8, 155, 161,
    253, 68, 227, 219, 217, 138, 0, 0, 0, 0,
];
pub const SYSTEM_PROGRAM_ID: Pubkey = [0u8; 32];
/// SPL Token: TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA
pub const TOKEN_PROGRAM_ID: Pubkey = [
    6, 221, 246, 225, 215, 101, 161, 147, 217, 203, 225, 70, 206, 235, 121, 172, 28, 180, 133, 237,
    95, 91, 55, 145, 58, 140, 245, 133, 126, 255, 0, 169,
];
/// Token-2022: TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb
pub const TOKEN_2022_PROGRAM_ID: Pubkey = [
    6, 221, 246, 225, 238, 117, 143, 222, 24, 66, 93, 188, 228, 108, 205, 218, 182, 26, 252, 77,
    131, 185, 13, 39, 254, 189, 249, 40, 216, 161, 139, 252,
];
/// Associated Token Account program: ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL
pub const ASSOCIATED_TOKEN_PROGRAM_ID: Pubkey = [
    140, 151, 37, 143, 78, 36, 137, 241, 187, 61, 16, 41, 20, 142, 13, 131, 11, 90, 19, 153, 218,
    255, 16, 132, 4, 142, 123, 216, 219, 233, 248, 89,
];

/// Meteora DLMM instruction discriminators (IDL of `@meteora-ag/dlmm`).
const DISC_INITIALIZE_POSITION: [u8; 8] = [219, 192, 234, 71, 190, 191, 102, 80];
const DISC_ADD_LIQ_BY_STRATEGY2: [u8; 8] = [3, 221, 149, 218, 111, 141, 118, 213];
const DISC_REMOVE_LIQ_BY_RANGE2: [u8; 8] = [204, 2, 195, 145, 53, 145, 145, 205];
const DISC_CLAIM_FEE2: [u8; 8] = [112, 191, 101, 171, 28, 144, 127, 187];
const DISC_INITIALIZE_POSITION_PDA: [u8; 8] = [46, 82, 125, 146, 85, 141, 228, 153];
const DISC_CLOSE_POSITION2: [u8; 8] = [174, 90, 35, 115, 186, 40, 147, 226];

/// Position envelope opened at genesis: 69 bins centred on the genesis active bin (Meteora allows <= 70).
pub const POSITION_HALF_WIDTH: i32 = 34;
pub const POSITION_WIDTH: i32 = 2 * POSITION_HALF_WIDTH + 1;
pub const MIN_OBS_FOR_REPRICE: u32 = 3;
/// Idle balance per token that the non-stranding check always tolerates: Meteora's per-bin rounding
/// leaves a few base units behind (measured 1-5 on the mainnet binary), and a side that holds only such
/// dust cannot be placed at all.
pub const STRAND_DUST: u64 = 256;
/// A roll removes from the old position and adds to the new one: up to 2 bin arrays each.
const MAX_BIN_ARRAYS: usize = 4;
/// `Ix 2` roll block after the common block: rent_vault(w) base new_position(w) system_program rent_sysvar.
const ROLL_ACCS: usize = 5;

/// PolPoolPDA layout (320 bytes, seeds = ["zappol", lb_pair, genesis_position, bump]):
/// [0..8]     disc "ZAPPOL01"
/// [8..40]    lb_pair            [40..72]   position (current; rewritten by a roll)
/// [72..104]  token_x_mint       [104..136] token_y_mint
/// [136..168] ata_x              [168..200] ata_y
/// [200] is_inverted  [201] bin_half_width  [202..204] drift_trigger_bins u16  [204..208] cooldown_secs u32
/// [208..212] min_obs_slots u32  [212] max_step_bins  [213..215] ewma_alpha_bps u16  [215] ratchet_mode
/// [216] strategy_type  [217] bump  [218..224] reserved
/// [224..232] ewma_bin_q16 i64   [232..240] last_obs_slot u64  [240..244] obs_count u32
/// [244..248] center_bin i32     [248..252] floor_bin i32      [252..256] reserved
/// [256..264] last_rebalance_ts i64  [264..272] rebalance_count u64  [272..280] reserved
/// [280..312] genesis_position   [312..316] position_epoch u32  [316] rent_vault_bump  [317..320] reserved
pub const POOL_SIZE: usize = 320;

// Errors 3001..3025
pub const ERR_INVALID_PARAMS: u32 = 3001;
pub const ERR_INVALID_LB_PAIR: u32 = 3002;
pub const ERR_INVALID_POSITION: u32 = 3003;
pub const ERR_INVALID_ATA: u32 = 3004;
pub const ERR_INVALID_MINT: u32 = 3005;
pub const ERR_INVALID_TOKEN_PROGRAM: u32 = 3006;
pub const ERR_INVALID_RESERVE: u32 = 3007;
pub const ERR_INVALID_CPI_TARGET: u32 = 3008;
pub const ERR_INVALID_EVENT_AUTHORITY: u32 = 3009;
pub const ERR_INVALID_MEMO_PROGRAM: u32 = 3010;
pub const ERR_INVALID_POOL: u32 = 3011;
pub const ERR_ALREADY_INITIALIZED: u32 = 3012;
pub const ERR_OBS_TOO_SOON: u32 = 3013;
pub const ERR_NOT_ENOUGH_OBS: u32 = 3014;
pub const ERR_COOLDOWN: u32 = 3015;
pub const ERR_DRIFT_NOT_MET: u32 = 3016;
pub const ERR_ACTIVE_OUTSIDE_TARGET: u32 = 3017;
pub const ERR_RATCHET_FLOOR: u32 = 3018;
pub const ERR_STRANDED_LIQUIDITY: u32 = 3019;
pub const ERR_INVALID_BIN_ARRAY: u32 = 3020;
pub const ERR_INVALID_BITMAP: u32 = 3021;
pub const ERR_ENVELOPE: u32 = 3022;
pub const ERR_MATH: u32 = 3023;
pub const ERR_INVALID_SYSTEM_ACCOUNT: u32 = 3024;
pub const ERR_INVALID_ROLL_ACCOUNT: u32 = 3025;

// ---------------------------------------------------------------------------------------------------------
// pure: decision logic (extracted verbatim by formal/diff/build.rs; modelled in PolAutonomous.lean)
// ---------------------------------------------------------------------------------------------------------

/// Genesis parameter bounds. Any value outside them refuses `Ix 0`.
pub fn validate_params(
    bin_half_width: u8,
    drift_trigger_bins: u16,
    cooldown_secs: u32,
    min_obs_slots: u32,
    max_step_bins: u8,
    ewma_alpha_bps: u16,
    ratchet_mode: u8,
    strategy_type: u8,
    is_inverted: u8,
) -> Result<(), u32> {
    if bin_half_width < 1 || bin_half_width > 34 {
        return Err(ERR_INVALID_PARAMS);
    }
    if drift_trigger_bins < 2 || cooldown_secs < 60 || min_obs_slots < 5 {
        return Err(ERR_INVALID_PARAMS);
    }
    if max_step_bins < 1 || max_step_bins > 20 {
        return Err(ERR_INVALID_PARAMS);
    }
    if ewma_alpha_bps < 500 || ewma_alpha_bps > 5000 {
        return Err(ERR_INVALID_PARAMS);
    }
    if ratchet_mode > 1 || strategy_type < 6 || strategy_type > 8 || is_inverted > 1 {
        return Err(ERR_INVALID_PARAMS);
    }
    Ok(())
}

/// `ewma_bin = floor(ewma_bin_q16 / 2^16)` (arithmetic shift).
pub fn ewma_bin(ewma_bin_q16: i64) -> i32 {
    (ewma_bin_q16 >> 16) as i32
}

/// One `ObserveOracle` step. Refuses unless `slot >= last_obs_slot + min_obs_slots`. The spot move is
/// clamped to `+-max_step_bins` before it is weighted, so one observation moves the EWMA by at most
/// `max_step_bins * 2^16 * alpha / 10_000 <= max_step_bins * 2^16` (Q16), whatever the spot bin is.
pub fn observe_step(
    ewma_bin_q16: i64,
    last_obs_slot: u64,
    slot: u64,
    min_obs_slots: u32,
    active_id: i32,
    max_step_bins: u8,
    ewma_alpha_bps: u16,
) -> Result<i64, u32> {
    if slot < last_obs_slot.saturating_add(min_obs_slots as u64) {
        return Err(ERR_OBS_TOO_SOON);
    }
    let cur = ewma_bin(ewma_bin_q16) as i64;
    let raw = active_id as i64 - cur;
    let m = max_step_bins as i64;
    let delta = if raw > m {
        m
    } else if raw < -m {
        -m
    } else {
        raw
    };
    let mag = (delta.unsigned_abs() * 65536 * ewma_alpha_bps as u64) / 10_000;
    let next = if delta >= 0 {
        ewma_bin_q16.checked_add(mag as i64)
    } else {
        ewma_bin_q16.checked_sub(mag as i64)
    };
    next.ok_or(ERR_MATH)
}

/// Liquidity range `[center - hw, center + hw]`, shifted (never widened) to fit inside the position's
/// `[pos_lower, pos_upper]`. If the position is narrower than `2*hw + 1`, the range is the whole position.
pub fn clamp_target(center: i32, bin_half_width: u8, pos_lower: i32, pos_upper: i32) -> Result<(i32, i32), u32> {
    if pos_lower > pos_upper {
        return Err(ERR_ENVELOPE);
    }
    let hw = bin_half_width as i64;
    let lo = pos_lower as i64;
    let hi = pos_upper as i64;
    let mut mn = center as i64 - hw;
    let mut mx = center as i64 + hw;
    if mn < lo {
        mn = lo;
        mx = if lo + 2 * hw < hi { lo + 2 * hw } else { hi };
    } else if mx > hi {
        mx = hi;
        mn = if hi - 2 * hw > lo { hi - 2 * hw } else { lo };
    }
    Ok((mn as i32, mx as i32))
}

/// Ratchet. Mode 0: floor unused. Mode 1: the floor follows the price up only. Canonical (our token is X,
/// price up = bin up): `min_bin >= floor`, new floor = `min_bin`. Inverted (our token is Y, price up = bin
/// down): `max_bin <= floor`, new floor = `max_bin`.
pub fn ratchet_floor(ratchet_mode: u8, is_inverted: bool, floor_bin: i32, min_bin: i32, max_bin: i32) -> Result<i32, u32> {
    if ratchet_mode == 0 {
        return Ok(floor_bin);
    }
    if !is_inverted {
        if min_bin < floor_bin {
            return Err(ERR_RATCHET_FLOOR);
        }
        Ok(min_bin)
    } else {
        if max_bin > floor_bin {
            return Err(ERR_RATCHET_FLOOR);
        }
        Ok(max_bin)
    }
}

/// `CrankReprice` gate and target. Returns `(min_bin, max_bin, new_floor_bin, new_center_bin, roll,
/// new_pos_lower)`. The target is always `[e - hw, e + hw]` around the EWMA bin `e`. If it fits inside the
/// current position, `roll` is false and `new_pos_lower = pos_lower`; otherwise `roll` is true and the
/// liquidity moves to a fresh 69-bin position `[e - 34, e + 34]`, whatever the distance (v1.1).
pub fn plan_reprice(
    ewma_bin_q16: i64,
    center_bin: i32,
    floor_bin: i32,
    bin_half_width: u8,
    drift_trigger_bins: u16,
    ratchet_mode: u8,
    is_inverted: bool,
    obs_count: u32,
    now_ts: i64,
    last_rebalance_ts: i64,
    cooldown_secs: u32,
    pos_lower: i32,
    pos_upper: i32,
    active_id: i32,
) -> Result<(i32, i32, i32, i32, bool, i32), u32> {
    if obs_count < MIN_OBS_FOR_REPRICE {
        return Err(ERR_NOT_ENOUGH_OBS);
    }
    if now_ts < last_rebalance_ts.saturating_add(cooldown_secs as i64) {
        return Err(ERR_COOLDOWN);
    }
    let e = ewma_bin(ewma_bin_q16);
    if (e as i64 - center_bin as i64).unsigned_abs() < drift_trigger_bins as u64 {
        return Err(ERR_DRIFT_NOT_MET);
    }
    if pos_lower > pos_upper {
        return Err(ERR_ENVELOPE);
    }
    let hw = bin_half_width as i64;
    let mn = e as i64 - hw;
    let mx = e as i64 + hw;
    let fits = mn >= pos_lower as i64 && mx <= pos_upper as i64;
    let new_lo = if fits { pos_lower as i64 } else { e as i64 - POSITION_HALF_WIDTH as i64 };
    let new_hi = if fits { pos_upper as i64 } else { e as i64 + POSITION_HALF_WIDTH as i64 };
    if mn < i32::MIN as i64 || mx > i32::MAX as i64 || new_lo < i32::MIN as i64 || new_hi > i32::MAX as i64 {
        return Err(ERR_MATH);
    }
    let (mn, mx) = (mn as i32, mx as i32);
    if active_id < mn || active_id > mx {
        return Err(ERR_ACTIVE_OUTSIDE_TARGET);
    }
    let nf = ratchet_floor(ratchet_mode, is_inverted, floor_bin, mn, mx)?;
    Ok((mn, mx, nf, e, !fits, new_lo as i32))
}

/// `CompoundFees` target: the current liquidity range, which must contain the active bin.
pub fn plan_compound(center_bin: i32, bin_half_width: u8, pos_lower: i32, pos_upper: i32, active_id: i32) -> Result<(i32, i32), u32> {
    let (mn, mx) = clamp_target(center_bin, bin_half_width, pos_lower, pos_upper)?;
    if active_id < mn || active_id > mx {
        return Err(ERR_ACTIVE_OUTSIDE_TARGET);
    }
    Ok((mn, mx))
}

/// Non-stranding post-condition per token: what stays idle after the add is at most 2% of what was
/// available before it (`>= 98%` deployed), or at most `STRAND_DUST` base units (rounding dust).
pub fn non_stranding_ok(pre_avail: u64, post_idle: u64) -> bool {
    post_idle <= STRAND_DUST || (post_idle as u128) * 100 <= (pre_avail as u128) * 2
}

// ---------------------------------------------------------------------------------------------------------
// Account plumbing
// ---------------------------------------------------------------------------------------------------------

#[inline(always)]
fn err(code: u32) -> ProgramError {
    ProgramError::Custom(code)
}

#[inline(always)]
fn read_u16(b: &[u8], o: usize) -> u16 {
    u16::from_le_bytes([b[o], b[o + 1]])
}
#[inline(always)]
fn read_i32(b: &[u8], o: usize) -> i32 {
    i32::from_le_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]])
}
#[inline(always)]
fn read_u32(b: &[u8], o: usize) -> u32 {
    u32::from_le_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]])
}
#[inline(always)]
fn read_u64(b: &[u8], o: usize) -> u64 {
    let mut a = [0u8; 8];
    a.copy_from_slice(&b[o..o + 8]);
    u64::from_le_bytes(a)
}
#[inline(always)]
fn read_i64(b: &[u8], o: usize) -> i64 {
    read_u64(b, o) as i64
}
#[inline(always)]
fn read_key(b: &[u8], o: usize) -> Pubkey {
    let mut k = [0u8; 32];
    k.copy_from_slice(&b[o..o + 32]);
    k
}

/// Live LbPair fields this program relies on.
struct LbPairView {
    active_id: i32,
    mint_x: Pubkey,
    mint_y: Pubkey,
    reserve_x: Pubkey,
    reserve_y: Pubkey,
}

fn read_lb_pair(lb_pair: &AccountInfo) -> Result<LbPairView, ProgramError> {
    if !lb_pair.is_owned_by(&METEORA_DLMM_PROGRAM_ID) {
        return Err(err(ERR_INVALID_LB_PAIR));
    }
    let d = lb_pair.try_borrow_data()?;
    if d.len() < 216 || d[0..8] != LB_PAIR_DISC || read_u16(&d, 80) == 0 {
        return Err(err(ERR_INVALID_LB_PAIR));
    }
    Ok(LbPairView {
        active_id: read_i32(&d, 76),
        mint_x: read_key(&d, 88),
        mint_y: read_key(&d, 120),
        reserve_x: read_key(&d, 152),
        reserve_y: read_key(&d, 184),
    })
}

/// Reads the PositionV2 envelope after checking it is Meteora's, of this LbPair, owned by the pool.
fn read_position(position: &AccountInfo, lb_pair: &Pubkey, pool: &Pubkey) -> Result<(i32, i32), ProgramError> {
    if !position.is_owned_by(&METEORA_DLMM_PROGRAM_ID) {
        return Err(err(ERR_INVALID_POSITION));
    }
    let d = position.try_borrow_data()?;
    if d.len() < 7920 || d[0..8] != POSITION_V2_DISC || &d[8..40] != lb_pair || &d[40..72] != pool {
        return Err(err(ERR_INVALID_POSITION));
    }
    let lo = read_i32(&d, 7912);
    let hi = read_i32(&d, 7916);
    if lo > hi {
        return Err(err(ERR_INVALID_POSITION));
    }
    Ok((lo, hi))
}

/// Mint must be the LbPair's mint and be owned by SPL Token or Token-2022; returns that token program id.
fn check_mint(mint: &AccountInfo, expected: &Pubkey) -> Result<&'static Pubkey, ProgramError> {
    if mint.key() != expected {
        return Err(err(ERR_INVALID_MINT));
    }
    if mint.is_owned_by(&TOKEN_PROGRAM_ID) {
        Ok(&TOKEN_PROGRAM_ID)
    } else if mint.is_owned_by(&TOKEN_2022_PROGRAM_ID) {
        Ok(&TOKEN_2022_PROGRAM_ID)
    } else {
        Err(err(ERR_INVALID_MINT))
    }
}

/// Token account owned by `token_program`, of `mint`, whose authority is `pool`. Returns its amount.
fn read_pool_ata(ata: &AccountInfo, token_program: &Pubkey, mint: &Pubkey, pool: &Pubkey) -> Result<u64, ProgramError> {
    if !ata.is_owned_by(token_program) {
        return Err(err(ERR_INVALID_ATA));
    }
    let d = ata.try_borrow_data()?;
    if d.len() < 165 || &d[0..32] != mint || &d[32..64] != pool {
        return Err(err(ERR_INVALID_ATA));
    }
    Ok(read_u64(&d, 64))
}

/// Accounts common to Ix 2 / Ix 3 (and Ix 0 at offset 4):
/// 0 pool(w) 1 lb_pair(w) 2 position(w) 3 bitmap_ext (Meteora id = none) 4 mint_x 5 mint_y 6 ata_x(w)
/// 7 ata_y(w) 8 reserve_x(w) 9 reserve_y(w) 10 token_x_program 11 token_y_program 12 memo 13 event_authority
/// 14 meteora_program, then (Ix 2 only) the roll block, then 1..=4 bin arrays of this LbPair.
const COMMON: usize = 15;

struct Ctx<'a> {
    pool: &'a AccountInfo,
    lb_pair: &'a AccountInfo,
    position: &'a AccountInfo,
    bitmap: &'a AccountInfo,
    mint_x: &'a AccountInfo,
    mint_y: &'a AccountInfo,
    ata_x: &'a AccountInfo,
    ata_y: &'a AccountInfo,
    reserve_x: &'a AccountInfo,
    reserve_y: &'a AccountInfo,
    tp_x: &'a AccountInfo,
    tp_y: &'a AccountInfo,
    memo: &'a AccountInfo,
    event_authority: &'a AccountInfo,
    meteora: &'a AccountInfo,
    bin_arrays: &'a [AccountInfo],
    bump: u8,
}

/// Validates everything in the common block that does not depend on stored pool state, against the live
/// LbPair: mints, token programs, reserves, CPI target, event authority, memo, bitmap, bin arrays.
fn bind_common<'a>(accs: &'a [AccountInfo], bins: &'a [AccountInfo], lb: &LbPairView) -> Result<Ctx<'a>, ProgramError> {
    if accs.len() < COMMON || bins.is_empty() || bins.len() > MAX_BIN_ARRAYS {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let c = Ctx {
        pool: &accs[0],
        lb_pair: &accs[1],
        position: &accs[2],
        bitmap: &accs[3],
        mint_x: &accs[4],
        mint_y: &accs[5],
        ata_x: &accs[6],
        ata_y: &accs[7],
        reserve_x: &accs[8],
        reserve_y: &accs[9],
        tp_x: &accs[10],
        tp_y: &accs[11],
        memo: &accs[12],
        event_authority: &accs[13],
        meteora: &accs[14],
        bin_arrays: bins,
        bump: 0,
    };
    if c.meteora.key() != &METEORA_DLMM_PROGRAM_ID {
        return Err(err(ERR_INVALID_CPI_TARGET));
    }
    if c.event_authority.key() != &METEORA_EVENT_AUTHORITY {
        return Err(err(ERR_INVALID_EVENT_AUTHORITY));
    }
    if c.memo.key() != &MEMO_PROGRAM_ID {
        return Err(err(ERR_INVALID_MEMO_PROGRAM));
    }
    let tpx = check_mint(c.mint_x, &lb.mint_x)?;
    let tpy = check_mint(c.mint_y, &lb.mint_y)?;
    if c.tp_x.key() != tpx || c.tp_y.key() != tpy {
        return Err(err(ERR_INVALID_TOKEN_PROGRAM));
    }
    if c.reserve_x.key() != &lb.reserve_x || c.reserve_y.key() != &lb.reserve_y {
        return Err(err(ERR_INVALID_RESERVE));
    }
    if c.bitmap.key() != &METEORA_DLMM_PROGRAM_ID && !c.bitmap.is_owned_by(&METEORA_DLMM_PROGRAM_ID) {
        return Err(err(ERR_INVALID_BITMAP));
    }
    for b in c.bin_arrays {
        if !b.is_owned_by(&METEORA_DLMM_PROGRAM_ID) {
            return Err(err(ERR_INVALID_BIN_ARRAY));
        }
        let d = b.try_borrow_data()?;
        if d.len() < 56 || d[0..8] != BIN_ARRAY_DISC || &d[24..56] != c.lb_pair.key() {
            return Err(err(ERR_INVALID_BIN_ARRAY));
        }
    }
    Ok(c)
}

/// Stored pool state (copied out so no borrow is held across a CPI).
#[derive(Clone, Copy)]
struct PoolState {
    lb_pair: Pubkey,
    position: Pubkey,
    mint_x: Pubkey,
    mint_y: Pubkey,
    ata_x: Pubkey,
    ata_y: Pubkey,
    is_inverted: bool,
    bin_half_width: u8,
    drift_trigger_bins: u16,
    cooldown_secs: u32,
    min_obs_slots: u32,
    max_step_bins: u8,
    ewma_alpha_bps: u16,
    ratchet_mode: u8,
    strategy_type: u8,
    bump: u8,
    ewma_bin_q16: i64,
    last_obs_slot: u64,
    obs_count: u32,
    center_bin: i32,
    floor_bin: i32,
    last_rebalance_ts: i64,
    rebalance_count: u64,
    genesis_position: Pubkey,
    position_epoch: u32,
    rent_vault_bump: u8,
}

/// Loads the pool: owned by this program, right size and discriminator, and its address re-derives from
/// the stored `(lb_pair, genesis_position, bump)`.
fn load_pool(program_id: &Pubkey, pool: &AccountInfo) -> Result<PoolState, ProgramError> {
    if !pool.is_owned_by(program_id) || !pool.is_writable() {
        return Err(err(ERR_INVALID_POOL));
    }
    let d = pool.try_borrow_data()?;
    if d.len() != POOL_SIZE || d[0..8] != POL_DISC {
        return Err(err(ERR_INVALID_POOL));
    }
    let s = PoolState {
        lb_pair: read_key(&d, 8),
        position: read_key(&d, 40),
        mint_x: read_key(&d, 72),
        mint_y: read_key(&d, 104),
        ata_x: read_key(&d, 136),
        ata_y: read_key(&d, 168),
        is_inverted: d[200] == 1,
        bin_half_width: d[201],
        drift_trigger_bins: read_u16(&d, 202),
        cooldown_secs: read_u32(&d, 204),
        min_obs_slots: read_u32(&d, 208),
        max_step_bins: d[212],
        ewma_alpha_bps: read_u16(&d, 213),
        ratchet_mode: d[215],
        strategy_type: d[216],
        bump: d[217],
        ewma_bin_q16: read_i64(&d, 224),
        last_obs_slot: read_u64(&d, 232),
        obs_count: read_u32(&d, 240),
        center_bin: read_i32(&d, 244),
        floor_bin: read_i32(&d, 248),
        last_rebalance_ts: read_i64(&d, 256),
        rebalance_count: read_u64(&d, 264),
        genesis_position: read_key(&d, 280),
        position_epoch: read_u32(&d, 312),
        rent_vault_bump: d[316],
    };
    drop(d);
    let derived = create_program_address(&[POOL_SEED, &s.lb_pair, &s.genesis_position, &[s.bump]], program_id)
        .map_err(|_| err(ERR_INVALID_POOL))?;
    if &derived != pool.key() {
        return Err(err(ERR_INVALID_POOL));
    }
    Ok(s)
}

/// Binds a loaded pool to the common block: same LbPair, position, mints and ATAs as stored.
fn bind_pool_accounts(c: &Ctx, s: &PoolState) -> Result<(), ProgramError> {
    if c.lb_pair.key() != &s.lb_pair {
        return Err(err(ERR_INVALID_LB_PAIR));
    }
    if c.position.key() != &s.position {
        return Err(err(ERR_INVALID_POSITION));
    }
    if c.mint_x.key() != &s.mint_x || c.mint_y.key() != &s.mint_y {
        return Err(err(ERR_INVALID_MINT));
    }
    if c.ata_x.key() != &s.ata_x || c.ata_y.key() != &s.ata_y {
        return Err(err(ERR_INVALID_ATA));
    }
    Ok(())
}

fn write_dynamic(pool: &AccountInfo, s: &PoolState) -> ProgramResult {
    let mut d = pool.try_borrow_mut_data()?;
    d[224..232].copy_from_slice(&s.ewma_bin_q16.to_le_bytes());
    d[232..240].copy_from_slice(&s.last_obs_slot.to_le_bytes());
    d[240..244].copy_from_slice(&s.obs_count.to_le_bytes());
    d[244..248].copy_from_slice(&s.center_bin.to_le_bytes());
    d[248..252].copy_from_slice(&s.floor_bin.to_le_bytes());
    d[256..264].copy_from_slice(&s.last_rebalance_ts.to_le_bytes());
    d[264..272].copy_from_slice(&s.rebalance_count.to_le_bytes());
    d[40..72].copy_from_slice(&s.position);
    d[312..316].copy_from_slice(&s.position_epoch.to_le_bytes());
    Ok(())
}

// ---------------------------------------------------------------------------------------------------------
// Meteora CPIs (built here, never taken from the caller)
// ---------------------------------------------------------------------------------------------------------

const MAX_CPI_ACCS: usize = 15 + MAX_BIN_ARRAYS;

/// Invokes Meteora signed by the pool PDA (`["zappol", lb_pair, genesis_position, bump]`).
fn pool_signer_invoke(c: &Ctx, data: &[u8], metas: &[AccountMeta], infos: &[&AccountInfo], lb_pair: &Pubkey, genesis_position: &Pubkey) -> ProgramResult {
    let ix = Instruction { program_id: &METEORA_DLMM_PROGRAM_ID, accounts: metas, data };
    let bump = [c.bump];
    let seeds = [
        Seed::from(POOL_SEED),
        Seed::from(lb_pair.as_ref()),
        Seed::from(genesis_position.as_ref()),
        Seed::from(&bump[..]),
    ];
    let signer = Signer::from(&seeds);
    slice_invoke_signed(&ix, infos, &[signer])
}

fn bitmap_meta<'a>(c: &Ctx<'a>) -> AccountMeta<'a> {
    if c.bitmap.key() == &METEORA_DLMM_PROGRAM_ID {
        AccountMeta::readonly(c.bitmap.key())
    } else {
        AccountMeta::writable(c.bitmap.key())
    }
}

/// `add_liquidity_by_strategy2`: user tokens are the pool's ATAs, reserves are the LbPair's.
fn cpi_add_liquidity(c: &Ctx, position: &AccountInfo, amount_x: u64, amount_y: u64, active_id: i32, min_bin: i32, max_bin: i32, strategy_type: u8, lb_pair: &Pubkey, genesis: &Pubkey) -> ProgramResult {
    // disc(8) amount_x(8) amount_y(8) active_id(4) max_active_bin_slippage(4) min_bin(4) max_bin(4)
    // strategy_type(1) parameteres(64) remaining_accounts_info.slices len(4) = 109 bytes
    let mut data = [0u8; 109];
    data[0..8].copy_from_slice(&DISC_ADD_LIQ_BY_STRATEGY2);
    data[8..16].copy_from_slice(&amount_x.to_le_bytes());
    data[16..24].copy_from_slice(&amount_y.to_le_bytes());
    data[24..28].copy_from_slice(&active_id.to_le_bytes());
    data[28..32].copy_from_slice(&0i32.to_le_bytes());
    data[32..36].copy_from_slice(&min_bin.to_le_bytes());
    data[36..40].copy_from_slice(&max_bin.to_le_bytes());
    data[40] = strategy_type;
    let n = 14 + c.bin_arrays.len();
    let mut metas: [AccountMeta; MAX_CPI_ACCS] = core::array::from_fn(|_| AccountMeta::readonly(&SYSTEM_PROGRAM_ID));
    let mut infos: [&AccountInfo; MAX_CPI_ACCS] = [c.pool; MAX_CPI_ACCS];
    let fixed: [(AccountMeta, &AccountInfo); 14] = [
        (AccountMeta::writable(position.key()), position),
        (AccountMeta::writable(c.lb_pair.key()), c.lb_pair),
        (bitmap_meta(c), c.bitmap),
        (AccountMeta::writable(c.ata_x.key()), c.ata_x),
        (AccountMeta::writable(c.ata_y.key()), c.ata_y),
        (AccountMeta::writable(c.reserve_x.key()), c.reserve_x),
        (AccountMeta::writable(c.reserve_y.key()), c.reserve_y),
        (AccountMeta::readonly(c.mint_x.key()), c.mint_x),
        (AccountMeta::readonly(c.mint_y.key()), c.mint_y),
        (AccountMeta::readonly_signer(c.pool.key()), c.pool),
        (AccountMeta::readonly(c.tp_x.key()), c.tp_x),
        (AccountMeta::readonly(c.tp_y.key()), c.tp_y),
        (AccountMeta::readonly(c.event_authority.key()), c.event_authority),
        (AccountMeta::readonly(c.meteora.key()), c.meteora),
    ];
    for (i, (m, a)) in fixed.into_iter().enumerate() {
        metas[i] = m;
        infos[i] = a;
    }
    for (i, b) in c.bin_arrays.iter().enumerate() {
        metas[14 + i] = AccountMeta::writable(b.key());
        infos[14 + i] = b;
    }
    pool_signer_invoke(c, &data, &metas[..n], &infos[..n], lb_pair, genesis)
}

/// `remove_liquidity_by_range2` over the whole position, 100%. Tokens return to the pool's ATAs.
fn cpi_remove_all(c: &Ctx, position: &AccountInfo, pos_lower: i32, pos_upper: i32, lb_pair: &Pubkey, genesis: &Pubkey) -> ProgramResult {
    // disc(8) from(4) to(4) bps(2) slices len(4) = 22
    let mut data = [0u8; 22];
    data[0..8].copy_from_slice(&DISC_REMOVE_LIQ_BY_RANGE2);
    data[8..12].copy_from_slice(&pos_lower.to_le_bytes());
    data[12..16].copy_from_slice(&pos_upper.to_le_bytes());
    data[16..18].copy_from_slice(&10_000u16.to_le_bytes());
    let n = 15 + c.bin_arrays.len();
    let mut metas: [AccountMeta; MAX_CPI_ACCS] = core::array::from_fn(|_| AccountMeta::readonly(&SYSTEM_PROGRAM_ID));
    let mut infos: [&AccountInfo; MAX_CPI_ACCS] = [c.pool; MAX_CPI_ACCS];
    let fixed: [(AccountMeta, &AccountInfo); 15] = [
        (AccountMeta::writable(position.key()), position),
        (AccountMeta::writable(c.lb_pair.key()), c.lb_pair),
        (bitmap_meta(c), c.bitmap),
        (AccountMeta::writable(c.ata_x.key()), c.ata_x),
        (AccountMeta::writable(c.ata_y.key()), c.ata_y),
        (AccountMeta::writable(c.reserve_x.key()), c.reserve_x),
        (AccountMeta::writable(c.reserve_y.key()), c.reserve_y),
        (AccountMeta::readonly(c.mint_x.key()), c.mint_x),
        (AccountMeta::readonly(c.mint_y.key()), c.mint_y),
        (AccountMeta::readonly_signer(c.pool.key()), c.pool),
        (AccountMeta::readonly(c.tp_x.key()), c.tp_x),
        (AccountMeta::readonly(c.tp_y.key()), c.tp_y),
        (AccountMeta::readonly(c.memo.key()), c.memo),
        (AccountMeta::readonly(c.event_authority.key()), c.event_authority),
        (AccountMeta::readonly(c.meteora.key()), c.meteora),
    ];
    for (i, (m, a)) in fixed.into_iter().enumerate() {
        metas[i] = m;
        infos[i] = a;
    }
    for (i, b) in c.bin_arrays.iter().enumerate() {
        metas[15 + i] = AccountMeta::writable(b.key());
        infos[15 + i] = b;
    }
    pool_signer_invoke(c, &data, &metas[..n], &infos[..n], lb_pair, genesis)
}

/// `claim_fee2` over the whole position. Fees land in the pool's ATAs.
fn cpi_claim_fee(c: &Ctx, position: &AccountInfo, pos_lower: i32, pos_upper: i32, lb_pair: &Pubkey, genesis: &Pubkey) -> ProgramResult {
    // disc(8) min(4) max(4) slices len(4) = 20
    let mut data = [0u8; 20];
    data[0..8].copy_from_slice(&DISC_CLAIM_FEE2);
    data[8..12].copy_from_slice(&pos_lower.to_le_bytes());
    data[12..16].copy_from_slice(&pos_upper.to_le_bytes());
    let n = 14 + c.bin_arrays.len();
    let mut metas: [AccountMeta; MAX_CPI_ACCS] = core::array::from_fn(|_| AccountMeta::readonly(&SYSTEM_PROGRAM_ID));
    let mut infos: [&AccountInfo; MAX_CPI_ACCS] = [c.pool; MAX_CPI_ACCS];
    let fixed: [(AccountMeta, &AccountInfo); 14] = [
        (AccountMeta::writable(c.lb_pair.key()), c.lb_pair),
        (AccountMeta::writable(position.key()), position),
        (AccountMeta::readonly_signer(c.pool.key()), c.pool),
        (AccountMeta::writable(c.reserve_x.key()), c.reserve_x),
        (AccountMeta::writable(c.reserve_y.key()), c.reserve_y),
        (AccountMeta::writable(c.ata_x.key()), c.ata_x),
        (AccountMeta::writable(c.ata_y.key()), c.ata_y),
        (AccountMeta::readonly(c.mint_x.key()), c.mint_x),
        (AccountMeta::readonly(c.mint_y.key()), c.mint_y),
        (AccountMeta::readonly(c.tp_x.key()), c.tp_x),
        (AccountMeta::readonly(c.tp_y.key()), c.tp_y),
        (AccountMeta::readonly(c.memo.key()), c.memo),
        (AccountMeta::readonly(c.event_authority.key()), c.event_authority),
        (AccountMeta::readonly(c.meteora.key()), c.meteora),
    ];
    for (i, (m, a)) in fixed.into_iter().enumerate() {
        metas[i] = m;
        infos[i] = a;
    }
    for (i, b) in c.bin_arrays.iter().enumerate() {
        metas[14 + i] = AccountMeta::writable(b.key());
        infos[14 + i] = b;
    }
    pool_signer_invoke(c, &data, &metas[..n], &infos[..n], lb_pair, genesis)
}

/// `close_position2` of the (emptied) current position; its rent goes to the rent vault.
fn cpi_close_position(c: &Ctx, position: &AccountInfo, rent_vault: &AccountInfo, lb_pair: &Pubkey, genesis: &Pubkey) -> ProgramResult {
    let metas = [
        AccountMeta::writable(position.key()),
        AccountMeta::readonly_signer(c.pool.key()),
        AccountMeta::writable(rent_vault.key()),
        AccountMeta::readonly(c.event_authority.key()),
        AccountMeta::readonly(c.meteora.key()),
    ];
    let infos = [position, c.pool, rent_vault, c.event_authority, c.meteora];
    pool_signer_invoke(c, &DISC_CLOSE_POSITION2, &metas, &infos, lb_pair, genesis)
}

/// `initialize_position_pda` of a 69-bin position at `lower`, owned by the pool. Payer = rent vault,
/// base = `["zappol_base", pool, epoch]`; all three PDAs sign.
#[allow(clippy::too_many_arguments)]
fn cpi_init_position_pda(
    c: &Ctx,
    rent_vault: &AccountInfo,
    base: &AccountInfo,
    new_position: &AccountInfo,
    system: &AccountInfo,
    rent_sysvar: &AccountInfo,
    lower: i32,
    s: &PoolState,
    epoch: u32,
    base_bump: u8,
) -> ProgramResult {
    let mut data = [0u8; 16];
    data[0..8].copy_from_slice(&DISC_INITIALIZE_POSITION_PDA);
    data[8..12].copy_from_slice(&lower.to_le_bytes());
    data[12..16].copy_from_slice(&POSITION_WIDTH.to_le_bytes());
    let metas = [
        AccountMeta::writable_signer(rent_vault.key()),
        AccountMeta::readonly_signer(base.key()),
        AccountMeta::writable(new_position.key()),
        AccountMeta::readonly(c.lb_pair.key()),
        AccountMeta::readonly_signer(c.pool.key()),
        AccountMeta::readonly(system.key()),
        AccountMeta::readonly(rent_sysvar.key()),
        AccountMeta::readonly(c.event_authority.key()),
        AccountMeta::readonly(c.meteora.key()),
    ];
    let infos = [rent_vault, base, new_position, c.lb_pair, c.pool, system, rent_sysvar, c.event_authority, c.meteora];
    let ix = Instruction { program_id: &METEORA_DLMM_PROGRAM_ID, accounts: &metas, data: &data };
    let pool_key = *c.pool.key();
    let pool_bump = [s.bump];
    let pool_seeds = [
        Seed::from(POOL_SEED),
        Seed::from(s.lb_pair.as_ref()),
        Seed::from(s.genesis_position.as_ref()),
        Seed::from(&pool_bump[..]),
    ];
    let epoch_le = epoch.to_le_bytes();
    let bb = [base_bump];
    let base_seeds = [Seed::from(BASE_SEED), Seed::from(pool_key.as_ref()), Seed::from(&epoch_le[..]), Seed::from(&bb[..])];
    let vb = [s.rent_vault_bump];
    let vault_seeds = [Seed::from(RENT_VAULT_SEED), Seed::from(pool_key.as_ref()), Seed::from(&vb[..])];
    slice_invoke_signed(&ix, &infos, &[Signer::from(&pool_seeds), Signer::from(&base_seeds), Signer::from(&vault_seeds)])
}

/// Deploys everything idle in the pool's ATAs into `[min_bin, max_bin]` and enforces non-stranding on
/// both tokens. Skips the CPI when both ATAs are empty.
fn deploy_idle(c: &Ctx, position: &AccountInfo, s: &PoolState, tp_x: &Pubkey, tp_y: &Pubkey, active_id: i32, min_bin: i32, max_bin: i32) -> ProgramResult {
    let pool = *c.pool.key();
    let pre_x = read_pool_ata(c.ata_x, tp_x, &s.mint_x, &pool)?;
    let pre_y = read_pool_ata(c.ata_y, tp_y, &s.mint_y, &pool)?;
    if pre_x == 0 && pre_y == 0 {
        return Ok(());
    }
    cpi_add_liquidity(c, position, pre_x, pre_y, active_id, min_bin, max_bin, s.strategy_type, &s.lb_pair, &s.genesis_position)?;
    let post_x = read_pool_ata(c.ata_x, tp_x, &s.mint_x, &pool)?;
    let post_y = read_pool_ata(c.ata_y, tp_y, &s.mint_y, &pool)?;
    if !non_stranding_ok(pre_x, post_x) || !non_stranding_ok(pre_y, post_y) {
        return Err(err(ERR_STRANDED_LIQUIDITY));
    }
    Ok(())
}

// ---------------------------------------------------------------------------------------------------------
// Instructions
// ---------------------------------------------------------------------------------------------------------

pub fn process_instruction(program_id: &Pubkey, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    let (&tag, rest) = data.split_first().ok_or(ProgramError::InvalidInstructionData)?;
    match tag {
        0 => ix_init_pol_pool(program_id, accounts, rest),
        1 => ix_observe_oracle(program_id, accounts, rest),
        2 => ix_crank_reprice(program_id, accounts, rest),
        3 => ix_compound_fees(program_id, accounts, rest),
        _ => Err(ProgramError::InvalidInstructionData),
    }
}

/// Ix 0: InitPolPool.
/// Accounts: 0 payer(s,w) 1 position(s,w, fresh keypair) 2 system_program 3 rent sysvar, then the common
/// block (pool PDA at 4). Data (17 bytes): bin_half_width u8, drift_trigger_bins u16, cooldown_secs u32,
/// min_obs_slots u32, max_step_bins u8, ewma_alpha_bps u16, ratchet_mode u8, strategy_type u8, is_inverted u8.
/// Tokens to seed are whatever the pool's ATAs hold (fund them earlier in the same transaction).
fn ix_init_pol_pool(program_id: &Pubkey, accounts: &[AccountInfo], rest: &[u8]) -> ProgramResult {
    if accounts.len() < 4 + COMMON + 1 || rest.len() != 17 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let payer = &accounts[0];
    let position = &accounts[1];
    let system = &accounts[2];
    let rent_sysvar = &accounts[3];
    if !payer.is_signer() || !payer.is_writable() || !position.is_signer() || !position.is_writable() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if system.key() != &SYSTEM_PROGRAM_ID || rent_sysvar.key() != &RENT_SYSVAR_ID {
        return Err(err(ERR_INVALID_SYSTEM_ACCOUNT));
    }

    let hw = rest[0];
    let drift = read_u16(rest, 1);
    let cooldown = read_u32(rest, 3);
    let min_obs = read_u32(rest, 7);
    let max_step = rest[11];
    let alpha = read_u16(rest, 12);
    let ratchet = rest[14];
    let strategy = rest[15];
    let inverted = rest[16];
    validate_params(hw, drift, cooldown, min_obs, max_step, alpha, ratchet, strategy, inverted).map_err(err)?;

    let common = &accounts[4..];
    let lb = read_lb_pair(&common[1])?;
    let mut c = bind_common(&common[..COMMON], &common[COMMON..], &lb)?;
    if c.position.key() != position.key() {
        return Err(err(ERR_INVALID_POSITION));
    }
    let lb_key = *c.lb_pair.key();
    let pos_key = *position.key();

    // Pool PDA: canonical bump, not yet initialised (pre-funded lamports are fine, data or owner are not).
    let (pool_key, bump) = find_program_address(&[POOL_SEED, &lb_key, &pos_key], program_id);
    if c.pool.key() != &pool_key || !c.pool.is_writable() {
        return Err(err(ERR_INVALID_POOL));
    }
    if c.pool.data_len() != 0 || !c.pool.is_owned_by(&SYSTEM_PROGRAM_ID) {
        return Err(err(ERR_ALREADY_INITIALIZED));
    }
    c.bump = bump;

    // Canonical ATAs of the pool PDA for each mint under that mint's token program.
    let tp_x = *c.tp_x.key();
    let tp_y = *c.tp_y.key();
    let (ata_x, _) = find_program_address(&[&pool_key, &tp_x, &lb.mint_x], &ASSOCIATED_TOKEN_PROGRAM_ID);
    let (ata_y, _) = find_program_address(&[&pool_key, &tp_y, &lb.mint_y], &ASSOCIATED_TOKEN_PROGRAM_ID);
    if c.ata_x.key() != &ata_x || c.ata_y.key() != &ata_y {
        return Err(err(ERR_INVALID_ATA));
    }
    read_pool_ata(c.ata_x, &tp_x, &lb.mint_x, &pool_key)?;
    read_pool_ata(c.ata_y, &tp_y, &lb.mint_y, &pool_key)?;

    // Create the pool account (pre-funded-safe: transfer shortfall, allocate, assign).
    let bump_arr = [bump];
    let seeds = [
        Seed::from(POOL_SEED),
        Seed::from(lb_key.as_ref()),
        Seed::from(pos_key.as_ref()),
        Seed::from(&bump_arr[..]),
    ];
    create_pda_account(payer, c.pool, POOL_SIZE, program_id, &[Signer::from(&seeds)])?;

    // Open the 69-bin Meteora position owned by the pool PDA.
    let active = lb.active_id;
    let pos_lower = active.checked_sub(POSITION_HALF_WIDTH).ok_or(err(ERR_MATH))?;
    {
        let mut data = [0u8; 16];
        data[0..8].copy_from_slice(&DISC_INITIALIZE_POSITION);
        data[8..12].copy_from_slice(&pos_lower.to_le_bytes());
        data[12..16].copy_from_slice(&POSITION_WIDTH.to_le_bytes());
        let metas = [
            AccountMeta::writable_signer(payer.key()),
            AccountMeta::writable_signer(position.key()),
            AccountMeta::readonly(c.lb_pair.key()),
            AccountMeta::readonly_signer(c.pool.key()),
            AccountMeta::readonly(system.key()),
            AccountMeta::readonly(rent_sysvar.key()),
            AccountMeta::readonly(c.event_authority.key()),
            AccountMeta::readonly(c.meteora.key()),
        ];
        let infos = [payer, position, c.lb_pair, c.pool, system, rent_sysvar, c.event_authority, c.meteora];
        pool_signer_invoke(&c, &data, &metas, &infos, &lb_key, &pos_key)?;
    }
    let (_, rent_vault_bump) = find_program_address(&[RENT_VAULT_SEED, &pool_key], program_id);
    let (pos_lo, pos_hi) = read_position(position, &lb_key, &pool_key)?;
    let (min_bin, max_bin) = clamp_target(active, hw, pos_lo, pos_hi).map_err(err)?;

    let clock = Clock::get()?;
    let s = PoolState {
        lb_pair: lb_key,
        position: pos_key,
        mint_x: lb.mint_x,
        mint_y: lb.mint_y,
        ata_x,
        ata_y,
        is_inverted: inverted == 1,
        bin_half_width: hw,
        drift_trigger_bins: drift,
        cooldown_secs: cooldown,
        min_obs_slots: min_obs,
        max_step_bins: max_step,
        ewma_alpha_bps: alpha,
        ratchet_mode: ratchet,
        strategy_type: strategy,
        bump,
        ewma_bin_q16: (active as i64) << 16,
        last_obs_slot: clock.slot,
        obs_count: 0,
        center_bin: active,
        floor_bin: if inverted == 1 { max_bin } else { min_bin },
        last_rebalance_ts: clock.unix_timestamp,
        rebalance_count: 0,
        genesis_position: pos_key,
        position_epoch: 0,
        rent_vault_bump,
    };
    {
        let mut d = c.pool.try_borrow_mut_data()?;
        d[0..8].copy_from_slice(&POL_DISC);
        d[8..40].copy_from_slice(&s.lb_pair);
        d[40..72].copy_from_slice(&s.position);
        d[72..104].copy_from_slice(&s.mint_x);
        d[104..136].copy_from_slice(&s.mint_y);
        d[136..168].copy_from_slice(&s.ata_x);
        d[168..200].copy_from_slice(&s.ata_y);
        d[200] = inverted;
        d[201] = hw;
        d[202..204].copy_from_slice(&drift.to_le_bytes());
        d[204..208].copy_from_slice(&cooldown.to_le_bytes());
        d[208..212].copy_from_slice(&min_obs.to_le_bytes());
        d[212] = max_step;
        d[213..215].copy_from_slice(&alpha.to_le_bytes());
        d[215] = ratchet;
        d[216] = strategy;
        d[217] = bump;
        d[280..312].copy_from_slice(&s.genesis_position);
        d[316] = rent_vault_bump;
    }
    write_dynamic(c.pool, &s)?;

    // Seed: deploy >= 98% of both ATAs into the genesis range.
    deploy_idle(&c, position, &s, &tp_x, &tp_y, active, min_bin, max_bin)
}

/// Ix 1: ObserveOracle. Accounts: 0 pool(w) 1 lb_pair. No signer.
fn ix_observe_oracle(program_id: &Pubkey, accounts: &[AccountInfo], rest: &[u8]) -> ProgramResult {
    if accounts.len() < 2 || !rest.is_empty() {
        return Err(ProgramError::InvalidInstructionData);
    }
    let mut s = load_pool(program_id, &accounts[0])?;
    if accounts[1].key() != &s.lb_pair {
        return Err(err(ERR_INVALID_LB_PAIR));
    }
    let lb = read_lb_pair(&accounts[1])?;
    let clock = Clock::get()?;
    s.ewma_bin_q16 = observe_step(
        s.ewma_bin_q16,
        s.last_obs_slot,
        clock.slot,
        s.min_obs_slots,
        lb.active_id,
        s.max_step_bins,
        s.ewma_alpha_bps,
    )
    .map_err(err)?;
    s.last_obs_slot = clock.slot;
    s.obs_count = s.obs_count.saturating_add(1);
    write_dynamic(&accounts[0], &s)
}

/// Loads pool + live LbPair + common block, all bound together; the bin arrays start after `extra`
/// accounts that follow the common block. Returns (ctx, state, lb view, envelope, token programs).
fn load_for_liquidity<'a>(
    program_id: &Pubkey,
    accounts: &'a [AccountInfo],
    extra: usize,
) -> Result<(Ctx<'a>, PoolState, LbPairView, (i32, i32), Pubkey, Pubkey), ProgramError> {
    if accounts.len() < COMMON + extra + 1 {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let s = load_pool(program_id, &accounts[0])?;
    if accounts[1].key() != &s.lb_pair {
        return Err(err(ERR_INVALID_LB_PAIR));
    }
    let lb = read_lb_pair(&accounts[1])?;
    let mut c = bind_common(&accounts[..COMMON], &accounts[COMMON + extra..], &lb)?;
    bind_pool_accounts(&c, &s)?;
    c.bump = s.bump;
    let env = read_position(c.position, &s.lb_pair, c.pool.key())?;
    let tp_x = *c.tp_x.key();
    let tp_y = *c.tp_y.key();
    Ok((c, s, lb, env, tp_x, tp_y))
}

/// Ix 2: CrankReprice. Accounts: the common block (position = the current one), the roll block
/// (15 rent_vault(w) 16 base 17 new_position(w) 18 system_program 19 rent sysvar; read only when the plan
/// rolls), then 1..=4 bin arrays covering the current position and the new range. No signer.
fn ix_crank_reprice(program_id: &Pubkey, accounts: &[AccountInfo], rest: &[u8]) -> ProgramResult {
    if !rest.is_empty() {
        return Err(ProgramError::InvalidInstructionData);
    }
    let (c, mut s, lb, (pos_lo, pos_hi), tp_x, tp_y) = load_for_liquidity(program_id, accounts, ROLL_ACCS)?;
    let now = Clock::get()?.unix_timestamp;
    let (min_bin, max_bin, new_floor, new_center, roll, new_lo) = plan_reprice(
        s.ewma_bin_q16,
        s.center_bin,
        s.floor_bin,
        s.bin_half_width,
        s.drift_trigger_bins,
        s.ratchet_mode,
        s.is_inverted,
        s.obs_count,
        now,
        s.last_rebalance_ts,
        s.cooldown_secs,
        pos_lo,
        pos_hi,
        lb.active_id,
    )
    .map_err(err)?;

    cpi_claim_fee(&c, c.position, pos_lo, pos_hi, &s.lb_pair, &s.genesis_position)?;
    cpi_remove_all(&c, c.position, pos_lo, pos_hi, &s.lb_pair, &s.genesis_position)?;
    if roll {
        let r = &accounts[COMMON..COMMON + ROLL_ACCS];
        let (rent_vault, base, new_position, system, rent_sysvar) = (&r[0], &r[1], &r[2], &r[3], &r[4]);
        if system.key() != &SYSTEM_PROGRAM_ID || rent_sysvar.key() != &RENT_SYSVAR_ID {
            return Err(err(ERR_INVALID_SYSTEM_ACCOUNT));
        }
        let pool_key = *c.pool.key();
        let vault = create_program_address(&[RENT_VAULT_SEED, &pool_key, &[s.rent_vault_bump]], program_id)
            .map_err(|_| err(ERR_INVALID_ROLL_ACCOUNT))?;
        if rent_vault.key() != &vault || !rent_vault.is_writable() || !rent_vault.is_owned_by(&SYSTEM_PROGRAM_ID) {
            return Err(err(ERR_INVALID_ROLL_ACCOUNT));
        }
        let epoch = s.position_epoch.checked_add(1).ok_or(err(ERR_MATH))?;
        let (base_key, base_bump) = find_program_address(&[BASE_SEED, &pool_key, &epoch.to_le_bytes()], program_id);
        if base.key() != &base_key || !new_position.is_writable() || new_position.key() == c.position.key() {
            return Err(err(ERR_INVALID_ROLL_ACCOUNT));
        }
        cpi_close_position(&c, c.position, rent_vault, &s.lb_pair, &s.genesis_position)?;
        cpi_init_position_pda(&c, rent_vault, base, new_position, system, rent_sysvar, new_lo, &s, epoch, base_bump)?;
        // Meteora derived the address from (lb_pair, base, lower, width); re-read what it created.
        let (lo, hi) = read_position(new_position, &s.lb_pair, &pool_key)?;
        if lo != new_lo || hi != new_lo + (POSITION_WIDTH - 1) {
            return Err(err(ERR_INVALID_POSITION));
        }
        s.position = *new_position.key();
        s.position_epoch = epoch;
        deploy_idle(&c, new_position, &s, &tp_x, &tp_y, lb.active_id, min_bin, max_bin)?;
    } else {
        deploy_idle(&c, c.position, &s, &tp_x, &tp_y, lb.active_id, min_bin, max_bin)?;
    }

    s.center_bin = new_center;
    s.floor_bin = new_floor;
    s.last_rebalance_ts = now;
    s.rebalance_count = s.rebalance_count.saturating_add(1);
    write_dynamic(c.pool, &s)
}

/// Ix 3: CompoundFees. Accounts: the common block. No signer.
fn ix_compound_fees(program_id: &Pubkey, accounts: &[AccountInfo], rest: &[u8]) -> ProgramResult {
    if !rest.is_empty() {
        return Err(ProgramError::InvalidInstructionData);
    }
    let (c, s, lb, (pos_lo, pos_hi), tp_x, tp_y) = load_for_liquidity(program_id, accounts, 0)?;
    let (min_bin, max_bin) = plan_compound(s.center_bin, s.bin_half_width, pos_lo, pos_hi, lb.active_id).map_err(err)?;
    cpi_claim_fee(&c, c.position, pos_lo, pos_hi, &s.lb_pair, &s.genesis_position)?;
    deploy_idle(&c, c.position, &s, &tp_x, &tp_y, lb.active_id, min_bin, max_bin)
}

/// Pre-funded-PDA-safe account creation (`Transfer(shortfall) + Allocate + Assign`), as in ZAPCRANK01.
fn create_pda_account(payer: &AccountInfo, pda: &AccountInfo, space: usize, owner_program: &Pubkey, signers: &[Signer]) -> ProgramResult {
    let rent_min = Rent::get()?.minimum_balance(space);
    let current = pda.lamports();
    if current < rent_min {
        let mut transfer_data = [0u8; 12];
        transfer_data[0..4].copy_from_slice(&2u32.to_le_bytes());
        transfer_data[4..12].copy_from_slice(&(rent_min - current).to_le_bytes());
        let metas = [AccountMeta::writable_signer(payer.key()), AccountMeta::writable(pda.key())];
        let ix = Instruction { program_id: &SYSTEM_PROGRAM_ID, accounts: &metas, data: &transfer_data };
        slice_invoke_signed(&ix, &[payer, pda], &[])?;
    }
    let mut alloc_data = [0u8; 12];
    alloc_data[0..4].copy_from_slice(&8u32.to_le_bytes());
    alloc_data[4..12].copy_from_slice(&(space as u64).to_le_bytes());
    let metas = [AccountMeta::writable_signer(pda.key())];
    let ix = Instruction { program_id: &SYSTEM_PROGRAM_ID, accounts: &metas, data: &alloc_data };
    slice_invoke_signed(&ix, &[pda], signers)?;
    let mut assign_data = [0u8; 36];
    assign_data[0..4].copy_from_slice(&1u32.to_le_bytes());
    assign_data[4..36].copy_from_slice(owner_program);
    let ix = Instruction { program_id: &SYSTEM_PROGRAM_ID, accounts: &metas, data: &assign_data };
    slice_invoke_signed(&ix, &[pda], signers)
}
