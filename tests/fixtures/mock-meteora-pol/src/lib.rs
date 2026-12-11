#![no_std]
#![allow(unexpected_cfgs)]

//! TEST-ONLY Meteora DLMM stand-in for the ZAPPOL01 LiteSVM suite. It is deliberately permissive: it checks
//! only that `sender`/`owner` signed, so every rejection in the suite comes from ZAPPOL01 itself.
//! Real SPL Token / Token-2022 `TransferChecked` CPIs move tokens between the caller's token accounts and
//! the reserves (reserve authority = the LbPair PDA, as on Meteora).
//!
//! Mock bookkeeping:
//! - PositionV2 (8120 bytes): disc, lb_pair@8, owner@40, deposited_x u64@72, deposited_y u64@80,
//!   last_add_min i32@88, last_add_max i32@92, add_count u32@96, lower@7912, upper@7916.
//! - LbPair (904 bytes): disc, active_id@76, bin_step@80, mints@88/120, reserves@152/184;
//!   test hooks: pending fee_x u64@800, fee_y u64@808, partial-fill grief flag @816 (1 = deposit only half),
//!   PDA seed nonce u64@820 and bump@828 (the LbPair is a PDA of this program and the reserves' authority).

use pinocchio::{
    account_info::AccountInfo,
    cpi::slice_invoke_signed,
    entrypoint,
    instruction::{AccountMeta, Instruction, Seed, Signer},
    program_error::ProgramError,
    pubkey::Pubkey,
    ProgramResult,
};

entrypoint!(process_instruction);

#[cfg(target_os = "solana")]
#[panic_handler]
fn panic(_info: &core::panic::PanicInfo) -> ! {
    unsafe { pinocchio::syscalls::abort() }
}

const DISC_INITIALIZE_POSITION: [u8; 8] = [219, 192, 234, 71, 190, 191, 102, 80];
const DISC_ADD2: [u8; 8] = [3, 221, 149, 218, 111, 141, 118, 213];
const DISC_REMOVE2: [u8; 8] = [204, 2, 195, 145, 53, 145, 145, 205];
const DISC_CLAIM2: [u8; 8] = [112, 191, 101, 171, 28, 144, 127, 187];
const POSITION_V2_DISC: [u8; 8] = [117, 176, 212, 199, 245, 180, 133, 182];
const POSITION_SIZE: u64 = 8120;
const SYSTEM: Pubkey = [0u8; 32];

fn rd_u64(b: &[u8], o: usize) -> u64 {
    let mut a = [0u8; 8];
    a.copy_from_slice(&b[o..o + 8]);
    u64::from_le_bytes(a)
}
fn rd_i32(b: &[u8], o: usize) -> i32 {
    i32::from_le_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]])
}

/// TransferChecked(12) via the token program that owns `mint`.
fn transfer_checked(tp: &AccountInfo, src: &AccountInfo, mint: &AccountInfo, dst: &AccountInfo, auth: &AccountInfo, amount: u64, signers: &[Signer]) -> ProgramResult {
    if amount == 0 {
        return Ok(());
    }
    let decimals = mint.try_borrow_data()?[44];
    let mut data = [0u8; 10];
    data[0] = 12;
    data[1..9].copy_from_slice(&amount.to_le_bytes());
    data[9] = decimals;
    let metas = [
        AccountMeta::writable(src.key()),
        AccountMeta::readonly(mint.key()),
        AccountMeta::writable(dst.key()),
        AccountMeta::readonly_signer(auth.key()),
    ];
    let ix = Instruction { program_id: tp.key(), accounts: &metas, data: &data };
    slice_invoke_signed(&ix, &[src, mint, dst, auth], signers)
}

pub fn process_instruction(program_id: &Pubkey, a: &[AccountInfo], data: &[u8]) -> ProgramResult {
    if data.len() < 8 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let disc = &data[0..8];
    if disc == DISC_INITIALIZE_POSITION {
        // payer, position, lb_pair, owner, system, rent, event_authority, program
        if a.len() < 8 || !a[0].is_signer() || !a[1].is_signer() || !a[3].is_signer() {
            return Err(ProgramError::MissingRequiredSignature);
        }
        let lower = rd_i32(data, 8);
        let width = rd_i32(data, 12);
        let lamports = 1_000_000_000u64.max(57_000_000);
        let mut cd = [0u8; 52];
        cd[0..4].copy_from_slice(&0u32.to_le_bytes());
        cd[4..12].copy_from_slice(&lamports.to_le_bytes());
        cd[12..20].copy_from_slice(&POSITION_SIZE.to_le_bytes());
        cd[20..52].copy_from_slice(program_id);
        let metas = [AccountMeta::writable_signer(a[0].key()), AccountMeta::writable_signer(a[1].key())];
        let ix = Instruction { program_id: &SYSTEM, accounts: &metas, data: &cd };
        slice_invoke_signed(&ix, &[&a[0], &a[1]], &[])?;
        let mut d = a[1].try_borrow_mut_data()?;
        d[0..8].copy_from_slice(&POSITION_V2_DISC);
        d[8..40].copy_from_slice(a[2].key());
        d[40..72].copy_from_slice(a[3].key());
        d[7912..7916].copy_from_slice(&lower.to_le_bytes());
        d[7916..7920].copy_from_slice(&(lower + width - 1).to_le_bytes());
        return Ok(());
    }

    if disc == DISC_ADD2 {
        // position, lb_pair, bitmap, user_x, user_y, reserve_x, reserve_y, mint_x, mint_y, sender, tpx, tpy, ea, program
        if a.len() < 14 || !a[9].is_signer() {
            return Err(ProgramError::MissingRequiredSignature);
        }
        let mut ax = rd_u64(data, 8);
        let mut ay = rd_u64(data, 16);
        let min_bin = rd_i32(data, 32);
        let max_bin = rd_i32(data, 36);
        if a[1].try_borrow_data()?[816] == 1 {
            ax /= 2;
            ay /= 2;
        }
        transfer_checked(&a[10], &a[3], &a[7], &a[5], &a[9], ax, &[])?;
        transfer_checked(&a[11], &a[4], &a[8], &a[6], &a[9], ay, &[])?;
        let mut d = a[0].try_borrow_mut_data()?;
        let dx = rd_u64(&d, 72) + ax;
        let dy = rd_u64(&d, 80) + ay;
        let n = u32::from_le_bytes([d[96], d[97], d[98], d[99]]) + 1;
        d[72..80].copy_from_slice(&dx.to_le_bytes());
        d[80..88].copy_from_slice(&dy.to_le_bytes());
        d[88..92].copy_from_slice(&min_bin.to_le_bytes());
        d[92..96].copy_from_slice(&max_bin.to_le_bytes());
        d[96..100].copy_from_slice(&n.to_le_bytes());
        return Ok(());
    }

    if disc == DISC_REMOVE2 {
        // position, lb_pair, bitmap, user_x, user_y, reserve_x, reserve_y, mint_x, mint_y, sender, tpx, tpy, memo, ea, program
        if a.len() < 15 || !a[9].is_signer() {
            return Err(ProgramError::MissingRequiredSignature);
        }
        let bps = u16::from_le_bytes([data[16], data[17]]) as u64;
        let (dx, dy) = {
            let d = a[0].try_borrow_data()?;
            (rd_u64(&d, 72), rd_u64(&d, 80))
        };
        let (rx, ry) = (dx * bps / 10_000, dy * bps / 10_000);
        reserve_out(program_id, &a[1], &a[10], &a[5], &a[7], &a[3], rx)?;
        reserve_out(program_id, &a[1], &a[11], &a[6], &a[8], &a[4], ry)?;
        let mut d = a[0].try_borrow_mut_data()?;
        d[72..80].copy_from_slice(&(dx - rx).to_le_bytes());
        d[80..88].copy_from_slice(&(dy - ry).to_le_bytes());
        return Ok(());
    }

    if disc == DISC_CLAIM2 {
        // lb_pair, position, sender, reserve_x, reserve_y, user_x, user_y, mint_x, mint_y, tpx, tpy, memo, ea, program
        if a.len() < 14 || !a[2].is_signer() {
            return Err(ProgramError::MissingRequiredSignature);
        }
        let (fx, fy) = {
            let d = a[0].try_borrow_data()?;
            (rd_u64(&d, 800), rd_u64(&d, 808))
        };
        reserve_out(program_id, &a[0], &a[9], &a[3], &a[7], &a[5], fx)?;
        reserve_out(program_id, &a[0], &a[10], &a[4], &a[8], &a[6], fy)?;
        let mut d = a[0].try_borrow_mut_data()?;
        d[800..816].copy_from_slice(&[0u8; 16]);
        return Ok(());
    }
    Err(ProgramError::InvalidInstructionData)
}

/// Reserve -> user transfer signed by the LbPair, which (as on real Meteora) is a PDA of this program and
/// the reserves' authority. LbPair seeds: ["lb_pair", nonce u64 LE @820], bump @828.
fn reserve_out(program_id: &Pubkey, lb_pair: &AccountInfo, tp: &AccountInfo, reserve: &AccountInfo, mint: &AccountInfo, user: &AccountInfo, amount: u64) -> ProgramResult {
    if amount == 0 {
        return Ok(());
    }
    let (nonce, bump) = {
        let d = lb_pair.try_borrow_data()?;
        let mut n = [0u8; 8];
        n.copy_from_slice(&d[820..828]);
        (n, d[828])
    };
    let expect = pinocchio::pubkey::create_program_address(&[b"lb_pair", &nonce, &[bump]], program_id)?;
    if &expect != lb_pair.key() {
        return Err(ProgramError::InvalidSeeds);
    }
    let bump_arr = [bump];
    let seeds = [Seed::from(b"lb_pair".as_slice()), Seed::from(&nonce[..]), Seed::from(&bump_arr[..])];
    transfer_checked(tp, reserve, mint, user, lb_pair, amount, &[Signer::from(&seeds)])
}
