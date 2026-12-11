import ZapLabs.Vault
import ZapLabs.IngressOracle
import ZapLabs.Crank

/-!
# `lake exe verify-vectors`

Evaluates the Lean models on boundary test vectors and prints one line per vector:
`KIND <inputs...> => <result>`. `diff/` (a Rust crate that compiles the *verbatim* function text
extracted from `program*/src/lib.rs`) reads these lines, recomputes every result with the real
Rust code, and fails on any mismatch. Run both with `./diff/run.sh`.
-/

open ZapLabs

def b2n (b : Bool) : Nat := if b then 1 else 0

def errName (e : String) : String :=
  if e.startsWith "Abort" then "Abort" else e

def showExcept {α} (f : α → String) : Except String α → String
  | .ok a => f a
  | .error e => "E:" ++ errName e

/-! Boundary values -/

def i32min : Int := -2147483648
def i32max : Int := 2147483647
def u64max : Nat := 18446744073709551615

def activeIds : List Int :=
  [i32min, -500001, -500000, -443636, -100000, -5000, -4436, -69, -1, 0, 1, 69, 4436, 5000,
   100000, 443636, 500000, 500001, i32max]
def binSteps : List Nat := [0, 1, 2, 5, 10, 25, 80, 100, 250, 400, 1000, 1001, 65535]
def tokenAmts : List Nat :=
  [0, 1, 7, 1000, 1000000, 1000000000, 4294967296, 1000000000000000, 9223372036854775808, u64max]

def fairLines : List String := Id.run do
  let mut out := []
  for t in tokenAmts do
    for a in activeIds do
      for bs in binSteps do
        for x in [true, false] do
          let r := Ingress.computeFair t a bs x
          out := s!"FAIR {t} {a} {bs} {b2n x} => {showExcept toString r}" :: out
  return out.reverse

def specs : List Crank.Spec :=
  [ ⟨0, 5, 1, -10, 0, 1, true⟩, ⟨0, 5, 1, -10, 0, 1, false⟩,
    ⟨0, 69, 2, -69, 0, 2, true⟩, ⟨1, 34, 3, -34, -1, 3, false⟩,
    ⟨0, 0, 1, 0, 0, 1, true⟩, ⟨0, 69, 1, 0, 0, 0, true⟩, ⟨0, 0, 0, -69, 0, 2, true⟩,
    ⟨0, 10, 1, -10, 0, 2, true⟩, ⟨-5, 5, 1, -5, 5, 1, true⟩, ⟨0, 32767, 1, -32768, 0, 1, true⟩ ]

def clampActives : List Int := [i32min, i32min + 5, -1000, -1, 0, 1, 100, 1000, i32max - 5, i32max]
def costs : List Int := [i32min, -1000, 0, 95, 100, 103, 1000, i32max]
def envelopes : List (Int × Int) :=
  [(-34, 34), (66, 134), (100, 100), (i32min, i32max), (1000, 1068), (-1069, -1000),
   (i32max - 68, i32max), (i32min, i32min + 68)]

def clampLines : List String := Id.run do
  let mut out := []
  for s in specs do
    for x in [true, false] do
      for a in clampActives do
        for c in costs do
          for (lo, hi) in envelopes do
            for side in [0, 1, 2, 3, 4] do
              let r := Crank.computeClampedSideRange s x a c lo hi side
              out := s!"CLAMP {s.askMinOff} {s.askMaxOff} {s.askShape} {s.bidMinOff} {s.bidMaxOff} {s.bidShape} {b2n s.costFloorLocked} {b2n x} {a} {c} {lo} {hi} {side} => {showExcept (fun t => s!"{t.minBin} {t.maxBin} {t.shape}") r}" :: out
  return out.reverse

def deployLines : List String :=
  ([0, 1, 2, 49, 50, 51, 99, 100, 101, 1000, 999999, 1000000000, 4294967295, u64max - 1, u64max] : List Nat).map
    fun a => s!"DEPLOY {a} => {Crank.minRequiredDeploy a}"

def splitLines : List String := Id.run do
  let mut out := []
  for cc in [true, false] do
    for io in [true, false] do
      for fee in ([0, 1, 10, 199, 200, 201, 65535] : List Nat) do
        for tot in ([0, 1, 890880, 1893119, 1893120, 1893121, 1000000000, 9223372036854775807, u64max] : List Nat) do
          for mr in ([0, 1893120, u64max] : List Nat) do
            let r := Vault.settleSplit cc io fee tot mr
            out := s!"SPLIT {b2n cc} {b2n io} {fee} {tot} {mr} => {r.1} {r.2}" :: out
  return out.reverse

def slipLines : List String := Id.run do
  let mut out := []
  for bs in ([1, 2, 3, 5, 10, 20, 25, 80, 100, 250, 1000, 65535] : List Nat) do
    for ms in ([0, 1, 4, 5, 9, 10, 99, 100, 101, 400, 1000, 9999, 65535] : List Nat) do
      out := s!"SLIP {bs} {ms} => {Crank.maxAllowedSlipBins bs ms}" :: out
  return out.reverse

def addLines : List String := Id.run do
  let mut out := []
  let t : Crank.ClampedTarget := ⟨100, 168, 2⟩
  for (ixActive, slip, mn, mx, st) in
      ([(500, 0, 100, 168, 7), (500, 1, 100, 168, 7), (500, -1, 100, 168, 7), (499, 0, 100, 168, 7),
        (500, 100, 100, 168, 7), (500, 101, 100, 168, 7), (500, 2, 99, 168, 7), (500, 2, 100, 169, 7),
        (500, 2, 100, 168, 3), (500, 2, 100, 168, 5), (500, 2, 100, 168, 6), (500, 2, 100, 168, 8),
        (500, 2, 100, 168, 9), (500, 2, 100, 168, 0), (500, 2, 100, 168, 255)] : List (Int × Int × Int × Int × Nat)) do
    for bs in ([1, 25, 100] : List Nat) do
      for ms in ([0, 50, 400] : List Nat) do
        for (x, lk, cb, chk) in ([(true, true, 101, true), (true, true, 100, true), (false, true, 167, true),
            (false, true, 168, true), (true, false, 101, true), (true, true, 101, false)] :
            List (Bool × Bool × Int × Bool)) do
          let a : Crank.AddIx := ⟨123, 456, ixActive, slip, mn, mx, st⟩
          let r := Crank.verifyAddLiquidity a t 500 bs ms x lk cb chk
          out := s!"ADD {ixActive} {slip} {mn} {mx} {st} {t.minBin} {t.maxBin} {t.shape} {bs} {ms} {b2n x} {b2n lk} {cb} {b2n chk} => {showExcept (fun p => s!"{p.1} {p.2}") r}" :: out
  return out.reverse

def main : IO Unit := do
  let all := fairLines ++ clampLines ++ deployLines ++ splitLines ++ slipLines ++ addLines
  for l in all do IO.println l
  IO.eprintln s!"verify-vectors: emitted {all.length} vectors"
