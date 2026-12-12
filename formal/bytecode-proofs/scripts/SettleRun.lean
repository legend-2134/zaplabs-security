-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.SettleEndToEnd

/-!
Runs the pinned ZAPPOS01 bytes in lean-svm on concrete `SettleSolToOwner`
instructions, from `Program.initState`, and compares return value and final
balances with the definitions `zappos01_settle_sol_to_owner` uses. This is
execution, not proof: it shows that successful settles exist (the theorem is
about those), and that each bad account makes the program fail.
-/
open Svm BytecodeProofs

def key (n : UInt8) : Pubkey := ⟨⟨Array.replicate 32 n⟩, by simp [ByteArray.size]⟩
def pid : Pubkey := key 7
def ownerK := key 11
def keeperK := key 12
def strangerK := key 13
def treasuryK := key 14
def positionK := key 15
def vaultK := key 16

def configK : Except String Pubkey := do
  for i in [0:255] do
    if let some a := derivePda pid.bytes #[cfgSeed] (some (UInt8.ofNat (255 - i))) then
      if h : a.size = 32 then return ⟨a, h⟩
  throw "no PDA"

def splice (b : ByteArray) (o : Nat) (x : ByteArray) : ByteArray := x.copySlice 0 b o x.size
def le (n v : Nat) : ByteArray := storeLE (Bytes.zeros n) 0 v n

def config (bps : Nat) : ByteArray :=
  let b := splice (Bytes.zeros 176) 0 (le 8 Zappos01.configTag)
  let b := splice b 40 keeperK.bytes
  let b := splice b 136 treasuryK.bytes
  splice b 168 (le 2 bps)

def vault (status lock : Nat) : ByteArray :=
  let b := splice (Bytes.zeros 144) 0 (le 8 Zappos01.vaultTag)
  let b := splice b 8 ownerK.bytes
  let b := splice b 40 positionK.bytes
  splice (splice b 138 (le 1 status)) 139 (le 1 lock)

structure Case where
  name : String
  ok : Bool
  caller : Pubkey := keeperK
  signs : Bool := true
  bps : Nat := 10
  status : Nat := 1
  lock : Nat := 0
  want : Nat := 0
  lamports : Nat := 3000000000
  ownerDest : Pubkey := ownerK
  treasury : Pubkey := treasuryK
  vaultOwner : Pubkey := pid
  badConfig : Bool := false
  /-- Balance of the position account, passed as a sixth account. -/
  position : Option Nat := none

def cases : List Case := [
  { name := "keeper, 10 bps", ok := true },
  { name := "owner, no fee", ok := true, caller := ownerK },
  { name := "keeper, 5000 bps in config, capped at 200", ok := true, bps := 5000 },
  { name := "keeper, 0 bps", ok := true, bps := 0 },
  { name := "owner of a locked vault", ok := true, caller := ownerK, lock := 1 },
  { name := "nothing above rent", ok := true, lamports := 700400 },
  { name := "keeper closes a withdrawn vault", ok := true, status := 2, want := 1 },
  { name := "owner closes a withdrawn vault", ok := true, caller := ownerK, status := 2, want := 1 },
  { name := "owner closes, position account gone", ok := true, caller := ownerK, want := 1, position := some 0 },
  { name := "close asked, position still there", ok := true, want := 1, position := some 5 },
  { name := "reject: stranger", ok := false, caller := strangerK },
  { name := "reject: caller did not sign", ok := false, signs := false },
  { name := "reject: keeper of a locked vault", ok := false, lock := 1 },
  { name := "reject: other owner destination", ok := false, ownerDest := strangerK },
  { name := "reject: other treasury", ok := false, treasury := strangerK },
  { name := "reject: other treasury, owner calls", ok := false, caller := ownerK, treasury := strangerK },
  { name := "reject: vault of another program", ok := false, vaultOwner := strangerK },
  { name := "reject: config is not the PDA", ok := false, badConfig := true }]

def rent : RentSysvar := ⟨2575, 0x3ff0000000000000, 0⟩
/-- Any CPI would fail the run. -/
def noCpi : Invoker := fun t _ cu => { txn := t, cu, result := .fail .programFailedToComplete }

def check (cfg : SerializeCfg) (c : Case) : Except String String := do
  let ck ← configK
  let callerBal := 5000000000
  let pos := c.position.map fun l => (positionK, (⟨l, ByteArray.empty, Pubkey.zero, false⟩ : Account))
  let table : Array (Pubkey × Account) := #[
    (c.caller, ⟨callerBal, ByteArray.empty, Pubkey.zero, false⟩),
    (if c.badConfig then key 99 else ck, ⟨2000000, config c.bps, pid, false⟩),
    (vaultK, ⟨c.lamports, vault c.status c.lock, c.vaultOwner, false⟩),
    (c.ownerDest, ⟨1000000000, ByteArray.empty, Pubkey.zero, false⟩),
    (c.treasury, ⟨2000000000, ByteArray.empty, Pubkey.zero, false⟩)] ++ pos.toArray
  -- One table entry per key: repeated positions become duplicate markers.
  let idx := fun (i : Nat) => (table.findIdx? (fun e => e.1.bytes == table[i]!.1.bytes)).getD i
  let t : TxnCtx := { keys := table.map (·.1) |>.push pid,
                      accounts := (table.map (·.2)).push ⟨1, ByteArray.empty, Pubkey.zero, true⟩ }
  let metas := (Array.range table.size).map fun i => ({ indexInTxn := idx i, indexInCaller := idx i, isWritable := true, isSigner := i == 0 && c.signs } : InstrAccount)
  let instr : InstrInfo := ⟨table.size, metas, ⟨#[4, UInt8.ofNat c.want]⟩⟩
  let sr ← match serializeParameters cfg t instr false with
    | .ok sr => pure sr
    | .error _ => throw "serialize"
  let f := FeatureSet.none
  let p := Zappos01.prog f
  let M : Memory := ⟨Zappos01.loaded.image.extract 0 Zappos01.loaded.rodataSz, Bytes.zeros stackMax,
    Bytes.zeros 32768, sr.inputRegions t instr, 0⟩
  let e : InvokeCtx := { features := f, txn := t, instr, isDeprecated := false, epochStakes := .unavailable,
                         sysvars := { rentEntry := some ⟨rent, rent.encode⟩ }, accMetas := sr.metas,
                         regions := sr.regions }
  match Svm.run p (syscallHandler f p.memCfg noCpi) (p.initState 200000 M 0) e with
  | .exit s _ =>
    let used := 200000 - s.cu
    if !c.ok then
      if s.getReg 0 = 0 then throw s!"{c.name}: accepted"
      return s!"{c.name}: error {s.getReg 0}, {used} CU"
    if s.getReg 0 ≠ 0 then throw s!"{c.name}: failed with {s.getReg 0}"
    let acc := fun (i : Nat) => t.accounts[idx i]!
    let total := if c.want = 1 ∧ (c.status = 2 ∨ c.position = some 0) then c.lamports
      else c.lamports - rentMinimum rent
    let fee := settleFee c.caller ownerK (acc 1) (acc 2) (rentMinimum rent)
    let bal := fun (i : Nat) => s.mem.read? p.memCfg (UInt64.ofNat ((sr.metas[i]!).vmAddr + 72)) 8
    let want := #[(2, c.lamports - total), (3, (acc 3).lamports + (total - fee)), (4, (acc 4).lamports + fee)]
    for (i, x) in want do
      if bal i ≠ some (UInt64.ofNat x) then throw s!"{c.name}: balance {i} is {bal i}, expected {x}"
    let tag := s.mem.read? p.memCfg (UInt64.ofNat ((sr.metas[2]!).vmAddr + 88)) 8
    let wiped := total = c.lamports
    if tag ≠ some (if wiped then 0 else UInt64.ofNat Zappos01.vaultTag) then throw s!"{c.name}: vault data"
    return s!"{c.name}: ok, paid {total}, fee {fee}{if wiped then ", data wiped" else ""}, {used} CU"
  | _ => throw s!"{c.name}: fault"

def main : IO UInt32 := do
  for (layout, cfg) in [("mainnet layout", mainnetLayout), ("flat layout", ⟨false, false, false⟩)] do
    for c in cases do
      match check cfg c with
      | .ok m => IO.println s!"{layout}: {m}"
      | .error m => IO.eprintln s!"FAIL {layout}: {m}"; return 1
  IO.println s!"settle runs: {2 * cases.length} as expected"
  return 0
