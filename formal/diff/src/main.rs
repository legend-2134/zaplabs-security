//! Differential test: Lean model outputs (`lake exe verify-vectors`) vs the verbatim Rust
//! functions extracted from `program*/src/lib.rs` by `build.rs`.
#![allow(dead_code, clippy::all)]
use pinocchio::program_error::ProgramError;
use std::io::{BufRead, BufReader};
use std::panic::{catch_unwind, AssertUnwindSafe};

mod ingress {
    use pinocchio::program_error::ProgramError;
    include!(concat!(env!("OUT_DIR"), "/ingress.rs"));
    pub fn fair(t: u64, a: i32, bs: u16, x: bool) -> Result<u128, ProgramError> {
        compute_fair_wsol_from_lb_pair(t, a, bs, x)
    }
}
mod crank {
    use pinocchio::program_error::ProgramError;
    include!(concat!(env!("OUT_DIR"), "/crank.rs"));
    pub fn clamp(spec: &[u8; 48], x: bool, a: i32, c: i32, lo: i32, hi: i32, side: u8)
        -> Result<(i32, i32, u8), ProgramError> {
        compute_clamped_side_range(spec, x, a, c, lo, hi, side).map(|t| (t.min_bin, t.max_bin, t.shape))
    }
    pub fn deploy(a: u64) -> u64 { min_required_deploy(a) }
    pub fn add(data: &[u8], t: (i32, i32, u8), a: i32, bs: u16, ms: u16, x: bool, lk: bool, cb: i32, chk: bool)
        -> Result<(u64, u64), ProgramError> {
        let target = ClampedTarget { min_bin: t.0, max_bin: t.1, shape: t.2 };
        verify_add_liquidity_payload(data, target, a, bs, ms, x, lk, cb, chk)
    }
    pub const DISC_V1: [u8; 8] = DISC_ADD_LIQ_V1;
    pub const MAX_SLIP: i32 = MAX_KEEPER_ADD_LIQ_SLIPPAGE_BINS;
}
mod pol {
    include!(concat!(env!("OUT_DIR"), "/pol.rs"));
}
mod vault {
    include!(concat!(env!("OUT_DIR"), "/vault.rs"));
}

fn err_name(e: &ProgramError) -> String {
    match e {
        ProgramError::Custom(1006) | ProgramError::Custom(2008) => "InvalidLbPair".into(),
        ProgramError::Custom(2003) => "SpecBinMismatch".into(),
        ProgramError::Custom(2004) => "CostFloorViolation".into(),
        ProgramError::Custom(2005) => "SpecShapeMismatch".into(),
        ProgramError::Custom(2006) => "SlippageExceeded".into(),
        ProgramError::Custom(2012) => "SideDisabled".into(),
        ProgramError::Custom(2014) => "EnvelopeEmpty".into(),
        ProgramError::Custom(2018) => "ActiveBinMismatch".into(),
        ProgramError::InvalidInstructionData => "InvalidInstructionData".into(),
        other => format!("{other:?}"),
    }
}

fn run<T, F: FnOnce() -> Result<T, ProgramError>>(f: F, show: impl Fn(T) -> String) -> String {
    match catch_unwind(AssertUnwindSafe(f)) {
        Ok(Ok(v)) => show(v),
        Ok(Err(e)) => format!("E:{}", err_name(&e)),
        Err(_) => "E:Abort".into(),
    }
}

fn b(s: &str) -> bool { s == "1" }

/// ZAPPOL01's pure functions return `Result<T, u32>` (custom error code); aborts become `E:Abort`.
fn pres<T, F: FnOnce() -> Result<T, u32>>(f: F, show: impl Fn(T) -> String) -> String {
    match catch_unwind(AssertUnwindSafe(f)) {
        Ok(Ok(v)) => show(v),
        Ok(Err(code)) => format!("E:{code}"),
        Err(_) => "E:Abort".into(),
    }
}
fn pres_wrap<T>(r: Result<T, u32>, show: impl Fn(T) -> String) -> String { pres(|| r, show) }

fn rust_result(kind: &str, a: &[&str]) -> String {
    match kind {
        "FAIR" => {
            let (t, act, bs, x) = (a[0].parse::<u64>().unwrap(), a[1].parse::<i32>().unwrap(),
                                   a[2].parse::<u64>().unwrap(), b(a[3]));
            // bin_step is a u16 field (`lp[80..82]`); values above 65535 are not representable.
            run(|| ingress::fair(t, act, bs as u16, x), |v| v.to_string())
        }
        "CLAMP" => {
            let n: Vec<i64> = a[..13].iter().map(|s| s.parse().unwrap()).collect();
            let mut spec = [0u8; 48];
            spec[0..8].copy_from_slice(b"ZAPSPEC1");
            spec[8] = 1;
            spec[12..14].copy_from_slice(&(n[0] as i16).to_le_bytes());
            spec[14..16].copy_from_slice(&(n[1] as i16).to_le_bytes());
            spec[16] = n[2] as u8;
            spec[17..19].copy_from_slice(&(n[3] as i16).to_le_bytes());
            spec[19..21].copy_from_slice(&(n[4] as i16).to_le_bytes());
            spec[21] = n[5] as u8;
            spec[22] = n[6] as u8;
            run(|| crank::clamp(&spec, n[7] == 1, n[8] as i32, n[9] as i32, n[10] as i32, n[11] as i32, n[12] as u8),
                |(lo, hi, s)| format!("{lo} {hi} {s}"))
        }
        "DEPLOY" => crank::deploy(a[0].parse().unwrap()).to_string(),
        "SPLIT" => {
            let (d, f) = vault::settle_split(b(a[0]), b(a[1]), a[2].parse().unwrap(),
                                             a[3].parse().unwrap(), a[4].parse().unwrap());
            format!("{d} {f}")
        }
        "SLIP" => {
            // verify_add_liquidity_payload computes this inline (lines 505-511); probe it through
            // the real function: the largest accepted `max_active_bin_slippage`.
            let bs: u16 = a[0].parse().unwrap();
            let ms: u16 = a[1].parse().unwrap();
            let mut best = -1i32;
            for slip in 0..=crank::MAX_SLIP + 1 {
                let mut d = [0u8; 105];
                d[0..8].copy_from_slice(&crank::DISC_V1);
                d[28..32].copy_from_slice(&slip.to_le_bytes());
                d[40] = 6;
                let r = crank::add(&d, (0, 0, 1), 0, bs, ms, true, false, 0, false);
                if r.is_ok() { best = slip; }
            }
            best.to_string()
        }
        "ADD" => {
            let n: Vec<i64> = a[..14].iter().map(|s| s.parse().unwrap()).collect();
            let mut d = [0u8; 105];
            d[0..8].copy_from_slice(&crank::DISC_V1);
            d[8..16].copy_from_slice(&123u64.to_le_bytes());
            d[16..24].copy_from_slice(&456u64.to_le_bytes());
            d[24..28].copy_from_slice(&(n[0] as i32).to_le_bytes());
            d[28..32].copy_from_slice(&(n[1] as i32).to_le_bytes());
            d[32..36].copy_from_slice(&(n[2] as i32).to_le_bytes());
            d[36..40].copy_from_slice(&(n[3] as i32).to_le_bytes());
            d[40] = n[4] as u8;
            run(|| crank::add(&d, (n[5] as i32, n[6] as i32, n[7] as u8), 500, n[8] as u16, n[9] as u16,
                              n[10] == 1, n[11] == 1, n[12] as i32, n[13] == 1),
                |(x, y)| format!("{x} {y}"))
        }
        "PPARAMS" => {
            let n: Vec<u64> = a[..9].iter().map(|s| s.parse().unwrap()).collect();
            pres_wrap(pol::validate_params(n[0] as u8, n[1] as u16, n[2] as u32, n[3] as u32, n[4] as u8,
                                      n[5] as u16, n[6] as u8, n[7] as u8, n[8] as u8), |_| "ok".into())
        }
        "POBS" => {
            pres_wrap(pol::observe_step(a[0].parse().unwrap(), a[1].parse().unwrap(), a[2].parse().unwrap(),
                                   a[3].parse().unwrap(), a[4].parse().unwrap(), a[5].parse().unwrap(),
                                   a[6].parse().unwrap()), |q| q.to_string())
        }
        "PCLAMP" => pres_wrap(pol::clamp_target(a[0].parse().unwrap(), a[1].parse().unwrap(), a[2].parse().unwrap(),
                                           a[3].parse().unwrap()), |(x, y)| format!("{x} {y}")),
        "PRATCHET" => pres_wrap(pol::ratchet_floor(a[0].parse().unwrap(), b(a[1]), a[2].parse().unwrap(),
                                              a[3].parse().unwrap(), a[4].parse().unwrap()), |f| f.to_string()),
        "PREPRICE" => pres_wrap(pol::plan_reprice(a[0].parse().unwrap(), a[1].parse().unwrap(), a[2].parse().unwrap(),
                                             a[3].parse().unwrap(), a[4].parse().unwrap(), a[5].parse().unwrap(),
                                             b(a[6]), a[7].parse().unwrap(), a[8].parse().unwrap(),
                                             a[9].parse().unwrap(), a[10].parse().unwrap(), a[11].parse().unwrap(),
                                             a[12].parse().unwrap(), a[13].parse().unwrap()),
                           |(mn, mx, f, c, roll, lo)| format!("{mn} {mx} {f} {c} {} {lo}", roll as u8)),
        "PCOMPOUND" => pres_wrap(pol::plan_compound(a[0].parse().unwrap(), a[1].parse().unwrap(), a[2].parse().unwrap(),
                                               a[3].parse().unwrap(), a[4].parse().unwrap()),
                            |(x, y)| format!("{x} {y}")),
        "PSTRAND" => (if pol::non_stranding_ok(a[0].parse().unwrap(), a[1].parse().unwrap()) { "1" } else { "0" }).into(),
        k => panic!("unknown vector kind {k}"),
    }
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let path = std::env::args().nth(1).expect("usage: zaplabs-formal-diff <vectors.txt>");
    let f = std::fs::File::open(&path).expect("open vectors");
    let (mut n, mut bad, mut skipped) = (0usize, 0usize, 0usize);
    for line in BufReader::new(f).lines() {
        let line = line.unwrap();
        let (lhs, lean) = line.split_once(" => ").expect("malformed line");
        let mut it = lhs.split(' ');
        let kind = it.next().unwrap();
        let args: Vec<&str> = it.collect();
        // `bin_step` is a u16 on-chain; the Lean model takes any Nat. Skip unrepresentable inputs.
        if kind == "FAIR" && args[2].parse::<u64>().unwrap() > u16::MAX as u64 { skipped += 1; continue; }
        let rust = rust_result(kind, &args);
        n += 1;
        if rust != lean {
            bad += 1;
            if bad <= 20 { eprintln!("MISMATCH {lhs}\n  lean: {lean}\n  rust: {rust}"); }
        }
    }
    println!("differential: {n} vectors compared, {bad} mismatches, {skipped} skipped");
    if bad > 0 || n == 0 { std::process::exit(1); }
}
