import ZapLabs.Vault
import ZapLabs.IngressOracle
import ZapLabs.Crank
import ZapLabs.PolAutonomous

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

/-! ZAPPOL01 (`program-pol`): flash-wick clamping, inverted ratchets, boundary bins. -/

def showNatErr {α} (f : α → String) : Except Nat α → String
  | .ok a => f a
  | .error e => s!"E:{e}"

def i64min : Int := -9223372036854775808
def i64max : Int := 9223372036854775807

def polParamLines : List String := Id.run do
  let base : List Nat := [5, 2, 60, 5, 20, 5000, 1, 6, 0]
  let alts : List (List Nat) :=
    [[0, 1, 34, 35, 255], [0, 1, 2, 3, 65535], [0, 59, 60, 61, 4294967295], [0, 4, 5, 6, 4294967295],
     [0, 1, 20, 21, 255], [0, 499, 500, 5000, 5001, 65535], [0, 1, 2, 255], [0, 5, 6, 8, 9, 255], [0, 1, 2, 255]]
  let mut out := []
  for i in List.range 9 do
    for v in alts.getD i [] do
      let n := base.set i v
      let r := Pol.validateParams (n.getD 0 0) (n.getD 1 0) (n.getD 2 0) (n.getD 3 0) (n.getD 4 0)
        (n.getD 5 0) (n.getD 6 0) (n.getD 7 0) (n.getD 8 0)
      out := s!"PPARAMS {" ".intercalate (n.map toString)} => {showNatErr (fun _ => "ok") r}" :: out
  return out.reverse

def polObsLines : List String := Id.run do
  let qs : List Int := [-1099511627776, -29074227200, -65537, -65536, -65535, -1, 0, 1, 32768, 65535,
    65536, 6553600, 6586368, 29074227200, 1099511627776]
  let actives : List Int := [i32min, -1048576, -500, -101, -1, 0, 1, 99, 100, 101, 120, 500, 1048576, i32max]
  let slots : List (Nat × Nat × Nat) := [(1000, 1000, 5), (1000, 1004, 5), (1000, 1005, 5), (0, 0, 5),
    (u64max - 2, u64max, 5), (u64max - 2, u64max - 1, 5), (u64max, u64max, 5), (7, 7, 0)]
  let mut out := []
  for q in qs do
    for a in actives do
      for (last, slot, mo) in slots do
        for ms in ([1, 5, 20, 255] : List Nat) do
          for al in ([0, 500, 5000, 10000, 65535] : List Nat) do
            let r := Pol.observeStep q last slot mo a ms al
            out := s!"POBS {q} {last} {slot} {mo} {a} {ms} {al} => {showNatErr toString r}" :: out
  return out.reverse

def polEnvelopes : List (Int × Int) :=
  [(-34, 34), (0, 0), (10, 5), (-10, 10), (66, 134), (0, 68), (i32min, i32min + 68), (i32max - 68, i32max)]

def polClampLines : List String := Id.run do
  let mut out := []
  for c in ([-1000, -40, -34, -30, -5, 0, 5, 30, 34, 40, 1000, i32min + 3, i32max - 3] : List Int) do
    for hw in ([0, 1, 5, 34, 35, 255] : List Nat) do
      for (lo, hi) in polEnvelopes do
        let r := Pol.clampTarget c hw lo hi
        out := s!"PCLAMP {c} {hw} {lo} {hi} => {showNatErr (fun p => s!"{p.1} {p.2}") r}" :: out
  return out.reverse

def polRatchetLines : List String := Id.run do
  let mut out := []
  for mode in ([0, 1, 2] : List Nat) do
    for inv in [true, false] do
      for fl in ([-10, 0, 10] : List Int) do
        for mn in ([-11, -10, 0, 9, 10, 11] : List Int) do
          for mx in ([-11, -10, 0, 9, 10, 11] : List Int) do
            let r := Pol.ratchetFloor mode inv fl mn mx
            out := s!"PRATCHET {mode} {b2n inv} {fl} {mn} {mx} => {showNatErr toString r}" :: out
  return out.reverse

def showRep (r : Except Nat (Int × Int × Int × Int × Bool × Int)) : String :=
  showNatErr (fun t => s!"{t.1} {t.2.1} {t.2.2.1} {t.2.2.2.1} {b2n t.2.2.2.2.1} {t.2.2.2.2.2}") r

def polRepriceLines : List String := Id.run do
  let mut out := []
  for q in ([0, 655360, 720895, -655360, -655361] : List Int) do
    for center in ([0, 8, 12] : List Int) do
      for fl in ([-5, 5, 8] : List Int) do
        for hw in ([1, 5] : List Nat) do
          for drift in ([2, 3] : List Nat) do
            for mode in ([0, 1] : List Nat) do
              for inv in [false, true] do
                for obs in ([2, 3] : List Nat) do
                  for (now, last, cd) in ([(100, 0, 60), (59, 0, 60), (60, 0, 60), (i64max, i64max - 10, 60),
                      (i64min, 0, 60)] : List (Int × Int × Nat)) do
                    for (lo, hi) in ([(-34, 34), (0, 8), (20, 10)] : List (Int × Int)) do
                      for a in ([-6, 4, 10, 16] : List Int) do
                        let r := Pol.planReprice q center fl hw drift mode inv obs now last cd lo hi a
                        out := s!"PREPRICE {q} {center} {fl} {hw} {drift} {mode} {b2n inv} {obs} {now} {last} {cd} {lo} {hi} {a} => {showRep r}" :: out
  -- v1.1 rolling: far moves (both signs, past 1,400 bins), envelope edges, i32 limits of the new position.
  for q in ([0, 65536 * 35, 65536 * 39, -65536 * 35, -65536 * 1500, 65536 * 100000, 65536 * 443636,
      -65536 * 443636, 65536 * (2147483647 - 34), 65536 * (2147483647 - 33), 65536 * (-2147483648 + 34),
      65536 * (-2147483648 + 33), 65536 * 2147483647] : List Int) do
    for hw in ([1, 5, 34, 35, 255] : List Nat) do
      for (lo, hi) in ([(-34, 34), (0, 68), (-1534, -1466), (i32min, i32min + 68), (i32max - 68, i32max),
          (5, 4)] : List (Int × Int)) do
        for da in ([-300, -35, -34, -5, -1, 0, 1, 5, 34, 35] : List Int) do
          for mode in ([0, 1] : List Nat) do
            for inv in [false, true] do
              let e := Pol.ewmaBin q
              let a := e + da
              if i32min ≤ a ∧ a ≤ i32max then
                let r := Pol.planReprice q 0 0 hw 2 mode inv 3 100 0 60 lo hi a
                out := s!"PREPRICE {q} 0 0 {hw} 2 {mode} {b2n inv} 3 100 0 60 {lo} {hi} {a} => {showRep r}" :: out
  return out.reverse

def polCompoundLines : List String := Id.run do
  let mut out := []
  for c in ([-40, -5, 0, 5, 40] : List Int) do
    for hw in ([1, 5, 34] : List Nat) do
      for (lo, hi) in polEnvelopes do
        for a in ([-40, -6, -5, 0, 5, 6, 40] : List Int) do
          let r := Pol.planCompound c hw lo hi a
          out := s!"PCOMPOUND {c} {hw} {lo} {hi} {a} => {showNatErr (fun p => s!"{p.1} {p.2}") r}" :: out
  return out.reverse

def polStrandLines : List String := Id.run do
  let vals : List Nat := [0, 1, 2, 49, 50, 51, 100, 255, 256, 257, 1000, 12800, 12850, 12851, 13000, 1000000,
    u64max - 1, u64max]
  let mut out := []
  for pre in vals do
    for post in vals do
      out := s!"PSTRAND {pre} {post} => {b2n (Pol.nonStranding pre post)}" :: out
  return out.reverse

def main : IO Unit := do
  let all := fairLines ++ clampLines ++ deployLines ++ splitLines ++ slipLines ++ addLines ++
    polParamLines ++ polObsLines ++ polClampLines ++ polRatchetLines ++ polRepriceLines ++
    polCompoundLines ++ polStrandLines
  for l in all do IO.println l
  IO.eprintln s!"verify-vectors: emitted {all.length} vectors"
