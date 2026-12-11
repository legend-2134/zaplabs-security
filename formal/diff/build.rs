//! Extracts the *verbatim* text of the arithmetic functions under proof from the on-chain program
//! sources, so the differential test runs the real Rust code rather than a re-implementation.
//! `program-pol` contributes its whole `pure` section (eight functions) unchanged.
//! The only edit is in `settle_split`: the inline block of `ix_settle_sol_to_owner`
//! (`program/src/lib.rs`, `let distributable = ...` through `let owner_lamports = ...`) is wrapped
//! in a function, and its early `return Ok(());` becomes `return (0, 0);`.
use std::{env, fs, path::Path};

fn src(rel: &str) -> String {
    let p = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").join(rel);
    println!("cargo:rerun-if-changed={}", p.display());
    fs::read_to_string(&p).unwrap_or_else(|e| panic!("read {}: {e}", p.display()))
}

/// Text of the item whose header line starts with `header` (e.g. `fn foo(`), through its matching `}`.
fn item(s: &str, header: &str) -> String {
    let start = s
        .lines()
        .scan(0usize, |off, l| { let o = *off; *off += l.len() + 1; Some((o, l)) })
        .find(|(_, l)| l.starts_with(header))
        .unwrap_or_else(|| panic!("item `{header}` not found"))
        .0;
    let open = start + s[start..].find('{').expect("no body");
    let mut depth = 0i32;
    for (i, c) in s[open..].char_indices() {
        match c {
            '{' => depth += 1,
            '}' => { depth -= 1; if depth == 0 { return s[start..open + i + 1].to_string(); } }
            _ => {}
        }
    }
    panic!("unbalanced braces in `{header}`");
}

/// Every single-line item whose line starts with `prefix`.
fn lines(s: &str, prefix: &str) -> String {
    s.lines().filter(|l| l.starts_with(prefix)).map(|l| format!("{l}\n")).collect()
}

fn main() {
    let out = env::var("OUT_DIR").unwrap();

    let ing = src("program-ingress/src/lib.rs");
    let mut a = String::new();
    a += &lines(&ing, "pub const ERR_");
    a += &lines(&ing, "pub const ORACLE_FLOOR_BPS");
    a += &lines(&ing, "pub const BPS_DENOM");
    a += "#[derive(Copy, Clone)]\n";
    a += &item(&ing, "struct Fp64");
    a += "\n";
    a += &item(&ing, "impl Fp64");
    a += "\n";
    a += &item(&ing, "fn compute_fair_wsol_from_lb_pair(");
    fs::write(Path::new(&out).join("ingress.rs"), a).unwrap();

    let cr = src("program-crank/src/lib.rs");
    let mut b = String::new();
    b += &lines(&cr, "pub const ERR_");
    b += &lines(&cr, "const DISC_ADD_LIQ_");
    b += &lines(&cr, "const MAX_KEEPER_ADD_LIQ_SLIPPAGE_BINS");
    for f in ["fn read_i16(", "fn read_i32(", "fn read_u64(", "fn min_required_deploy("] {
        b += &item(&cr, f);
        b += "\n";
    }
    b += "#[derive(Clone, Copy)]\n";
    b += &item(&cr, "struct ClampedTarget");
    b += "\n";
    b += &item(&cr, "fn compute_clamped_side_range(");
    b += "\n";
    b += &item(&cr, "fn verify_add_liquidity_payload(");
    fs::write(Path::new(&out).join("crank.rs"), b).unwrap();

    let pol = src("program-pol/src/lib.rs");
    let mut d = String::new();
    d += &lines(&pol, "pub const ERR_");
    d += &lines(&pol, "pub const MIN_OBS_FOR_REPRICE");
    d += &lines(&pol, "pub const STRAND_DUST");
    d += &lines(&pol, "pub const POSITION_HALF_WIDTH");
    for f in ["pub fn validate_params(", "pub fn ewma_bin(", "pub fn observe_step(", "pub fn clamp_target(",
              "pub fn ratchet_floor(", "pub fn plan_reprice(", "pub fn plan_compound(", "pub fn non_stranding_ok("] {
        d += &item(&pol, f);
        d += "\n";
    }
    fs::write(Path::new(&out).join("pol.rs"), d).unwrap();

    let v = src("program/src/lib.rs");
    let s0 = v.find("    let distributable = if can_close {").expect("settle anchor");
    let end_anchor = "    let owner_lamports = distributable.saturating_sub(fee_lamports);";
    let s1 = s0 + v[s0..].find(end_anchor).expect("settle end anchor") + end_anchor.len();
    let body = v[s0..s1].replace("return Ok(());", "return (0, 0);");
    let mut c = String::new();
    c += &lines(&v, "pub const MAX_FEE_BPS");
    c += "pub fn settle_split(can_close: bool, is_owner: bool, fee_bps: u16, total_lamports: u64, min_rent: u64) -> (u64, u64) {\n";
    c += &body;
    c += "\n    let _ = owner_lamports;\n    (distributable, fee_lamports)\n}\n";
    fs::write(Path::new(&out).join("vault.rs"), c).unwrap();
}
