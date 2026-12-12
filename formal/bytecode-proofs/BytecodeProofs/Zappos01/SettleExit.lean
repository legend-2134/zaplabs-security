-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Zappos01.Settle

/-!
# Settle: from the lamport moves to the program's exit

`settle_exits` runs the block of `Settle.lean` on to the program's return
value when the vault stays open. `settle_effects` restates a successful
payout as balances read back from the VM's memory. The last sections tie
the hypotheses to the parsed input of Milestone 2 and show they can be met.
-/

namespace BytecodeProofs.Zappos01
open Svm

/-! ## The return path -/

section
variable (f : FeatureSet) {F n v o t total isOwner closeVal : Nat} {fr : Frame} {M : Memory}

/-- The entrypoint's return value for the codes settle can return. -/
def exitCode : Nat → U64
  | 26 => 0                -- Ok
  | 11 => 0xC00000000      -- AccountBorrowFailed
  | _ => 0x1800000000      -- ArithmeticOverflow

/-- pc 3487 to the program's `exit`. -/
theorem code_exits {m : Machine} {code : Nat} (hc : code = 11 ∨ code = 23 ∨ code = 26)
    (st : Err [fr] code m) (hfr' : fr.pc = 4016) :
    ∃ k m', k ≤ 37 ∧ ExitsIn (prog f) k m m' ∧ m'.getReg 0 = exitCode code ∧ m'.mem = m.mem := by
  obtain ⟨hpc, hfr, h7⟩ := st
  have r : Reaches (prog f) 36 m fun m' => m'.pc = 4022 ∧ m'.frames = [] ∧
      m'.getReg 0 = exitCode code ∧ m'.mem = m.mem := by
    refine Reaches.bind (a := 5) (b := 31) (cut := fun m' => m'.pc = 4017 ∧ m'.frames = [] ∧
      (m'.getReg 0).toNat = code ∧ m'.mem = m.mem) ?_ ?_ (by decide)
    · xalu 3487
      xja 3488 1655
      xalus 1655 1656
      refine Reaches.next_at (pc := 1657) (by simp [sbpf]) (i1657 f)
        (exec_ret (fr := fr) (rest := []) (by simp [sbpf, hfr])) ?_
      exact .done ⟨by simp [sbpf, hfr'], by simp [sbpf], by simp [sbpf, h7], by simp [sbpf]⟩
    clear hpc hfr h7
    rintro m1 ⟨hpc, hfr, h0, hm⟩
    have hz : (m1.getReg 0 <<< 32 >>> 32).toNat = code := by
      rw [toNat_lo32, h0]; rcases hc with rfl | rfl | rfl <;> decide
    rw [← hm]
    rcases hc with rfl | rfl | rfl
    · xalus 4017 4018 4019 4020
      simp only [UInt64.reduceMod]
      generalize m1.getReg 0 <<< 32 >>> 32 = Z at *
      xjt 4021 4023
      xjf 4023
      xjf 4024
      xjf 4025
      xjf 4026
      xjf 4027
      xjf 4028
      xjf 4029
      xjf 4030
      xjf 4031
      xjf 4032
      xjf 4033
      xjt 4034 4060
      xlddw 4060 4061 0xC00000000
      xja 4062 4022
      exact .done ⟨by simp [sbpf], by simp [sbpf, hfr], by simp [sbpf, exitCode], by simp [sbpf]⟩
    · xalus 4017 4018 4019 4020
      simp only [UInt64.reduceMod]
      generalize m1.getReg 0 <<< 32 >>> 32 = Z at *
      xjt 4021 4023
      xjf 4023
      xjf 4024
      xjf 4025
      xjf 4026
      xjf 4027
      xjf 4028
      xjf 4029
      xjf 4030
      xjf 4031
      xjf 4032
      xjf 4033
      xjf 4034
      xjf 4035
      xjf 4036
      xjf 4037
      xjf 4038
      xjf 4039
      xjf 4040
      xjf 4041
      xjf 4042
      xjf 4043
      xjf 4044
      xjf 4045
      xjt 4046 4086
      xlddw 4086 4087 0x1800000000
      xja 4088 4022
      exact .done ⟨by simp [sbpf], by simp [sbpf, hfr], by simp [sbpf, exitCode], by simp [sbpf]⟩
    · xalus 4017 4018 4019 4020
      simp only [UInt64.reduceMod]
      generalize m1.getReg 0 <<< 32 >>> 32 = Z at *
      xjf 4021
      exact .done ⟨by simp [sbpf, hpc], by simp [sbpf, hfr], by simp [sbpf, exitCode], by simp [sbpf]⟩
  obtain ⟨k, m', hk, hx, hp⟩ := r.exits (b := 1) (N := 37)
    (post := fun m' => m'.getReg 0 = exitCode code ∧ m'.mem = m.mem)
    (fun m1 ⟨p, q, e, hm⟩ => ⟨1, m1, Nat.le_refl _,
      ExitsIn.exit_at p (i4022 f) (by simp [exec, q]), e, hm⟩) (by decide)
  exact ⟨k, m', hk, hx, hp⟩

/-- pc 2659: nothing to pay, return Ok. -/
theorem nothing_due {m : Machine} (st : At F n v o t total isOwner closeVal [fr] M 2659 m) :
    Reaches (prog f) 3 m fun m' => Err [fr] 26 m' ∧ m'.mem = m.mem := by
  obtain ⟨hpc, hfr, _⟩ := st
  xalu 2659
  xja 2660 709
  xja 709 3487
  exact .done ⟨⟨by simp [sbpf], by simp [sbpf, hfr], by simp [sbpf]⟩, by simp [sbpf]⟩

/-- pc 2711 with the vault kept open: return Ok. -/
theorem kept_open (room : Room F n) {m : Machine}
    (st : At F n v o t total isOwner 0 [fr] M 2711 m) :
    Reaches (prog f) 4 m fun m' => m'.pc = 1655 ∧ m'.frames = [fr] ∧ (m'.getReg 5).toNat = 26 ∧
      m'.mem = m.mem := by
  obtain ⟨hpc, hfr, hr10, hr9, s, hmem, hsz, hs, hcl⟩ := st
  obtain ⟨lo, hi, hz⟩ := room
  have h0 : slot s (F - 2704) = 0 := UInt64.toNat_inj.mp hcl
  refine step_stack_load (gaps f) (s := F - 2704) (pc := 2711) (M := M) (stk := s) hpc (i2711 f) hmem
    (by omega) (by omega) (by uint_omega) h0 ?_
  xjt 2712 1539
  xalu 1539
  xja 1540 1655
  exact .done ⟨by simp [sbpf], by simp [sbpf, hfr], by simp [sbpf], by simp [sbpf]⟩

/-- pc 1655 to the program's `exit` with `Ok`. -/
theorem ok_exits {m : Machine} (hpc : m.pc = 1655) (hfr : m.frames = [fr]) (hfr' : fr.pc = 4016)
    (h5 : (m.getReg 5).toNat = 26) :
    ∃ k m', k ≤ 9 ∧ ExitsIn (prog f) k m m' ∧ m'.getReg 0 = 0 ∧ m'.mem = m.mem := by
  have r : Reaches (prog f) 8 m fun m' => m'.pc = 4022 ∧ m'.frames = [] ∧
      m'.getReg 0 = 0 ∧ m'.mem = m.mem := by
    xalus 1655 1656
    refine Reaches.next_at (pc := 1657) (by simp [sbpf, hpc]) (i1657 f)
      (exec_ret (fr := fr) (rest := []) (by simp [sbpf, hfr])) ?_
    refine Reaches.bind (a := 0) (b := 5) (cut := fun m' => m'.pc = 4017 ∧ m'.frames = [] ∧
      (m'.getReg 0).toNat = 26 ∧ m'.mem = m.mem) (.done ⟨by simp [sbpf, hfr'], by simp [sbpf],
        by simp [sbpf, h5], by simp [sbpf]⟩) ?_ (by decide)
    clear hpc hfr h5
    rintro m1 ⟨hpc, hfr, h0, hm⟩
    have hz : (m1.getReg 0 <<< 32 >>> 32).toNat = 26 := by rw [toNat_lo32, h0]
    xalus 4017 4018 4019 4020
    simp only [UInt64.reduceMod]
    generalize m1.getReg 0 <<< 32 >>> 32 = Z at *
    xjf 4021
    exact .done ⟨by simp [sbpf, hpc], by simp [sbpf, hfr], by simp [sbpf], by simp [sbpf, hm]⟩
  obtain ⟨k, m', hk, hx, hp⟩ := r.exits (b := 1) (N := 9)
    (post := fun m' => m'.getReg 0 = 0 ∧ m'.mem = m.mem)
    (fun m1 ⟨p, q, e, hm⟩ => ⟨1, m1, Nat.le_refl _,
      ExitsIn.exit_at p (i4022 f) (by simp [exec, q]), e, hm⟩) (by decide)
  exact ⟨k, m', hk, hx, hp⟩

end

/-! ## Settle to the program's exit, vault kept open -/

section
variable (f : FeatureSet) {F n v o t isOwner : Nat} {fr : Frame} {M : Memory} {b : ByteArray}

/-- **From pc 2460 to the program's exit, vault kept open.** The program
runs at most 341 more instructions, executes no syscall (so no CPI), and
either
* returns 0 with nothing due and memory untouched;
* returns 0 having made exactly the writes of `settledMem`; or
* returns a nonzero error, on which the runtime discards every change. -/
theorem settle_exits {want status absent rent bps : Nat} {m : Machine}
    (st : SettleStart F n v o t isOwner want status absent rent bps [fr] M b m)
    (hfr : fr.pc = 4016) (keep : ¬ Closes want status absent) :
    let pay := lam b v - rent
    let fee := feeOf isOwner bps pay
    ∃ k m' s, k ≤ 341 ∧ ExitsIn (prog f) k m m' ∧
      (∀ j x, Machine.Steps (prog f) j m x → x.pc ≠ 3807) ∧
      ((m'.getReg 0 = 0 ∧ pay = 0 ∧ m'.mem = onStack M s) ∨
       (m'.getReg 0 = 0 ∧ pay ≠ 0 ∧ Payable b v o t pay fee ∧
          m'.mem = onStack (settledMem M b v o t pay fee) s) ∨
       (m'.getReg 0 ≠ 0 ∧ ¬ Payable b v o t pay fee)) := by
  intro pay fee
  obtain ⟨stk0, _⟩ := st.mem
  have blk := settle_block f st
  simp only [payout, ite_eq_right keep] at blk
  have key := blk.exits (b := 40) (N := 341)
    (post := fun m' => ∃ s, (m'.getReg 0 = 0 ∧ pay = 0 ∧ m'.mem = onStack M s) ∨
       (m'.getReg 0 = 0 ∧ pay ≠ 0 ∧ Payable b v o t pay fee ∧
          m'.mem = onStack (settledMem M b v o t pay fee) s) ∨
       (m'.getReg 0 ≠ 0 ∧ ¬ Payable b v o t pay fee)) ?_ (by decide)
  · obtain ⟨k, m', hk, hx, s, hp⟩ := key
    exact ⟨k, m', s, hk, hx, never_at_syscall hx (version f) (i3807 f), hp⟩
  rintro m1 (⟨z, c, s1⟩ | ⟨z, ok, s1⟩ | ⟨z, no, code, hc, e⟩)
  · obtain ⟨s, hm, _⟩ := s1.mem
    obtain ⟨k, m', hk, hx, e0, em⟩ := (nothing_due f s1).exits (b := 37) (N := 40)
      (post := fun m' => m'.getReg 0 = 0 ∧ m'.mem = m1.mem)
      (fun m2 ⟨e, hm2⟩ => by
        obtain ⟨k, m', hk, hx, e0, em⟩ := code_exits f (Or.inr (Or.inr rfl)) e hfr
        exact ⟨k, m', hk, hx, e0, em.trans hm2⟩) (by decide)
    exact ⟨k, m', hk, hx, s, Or.inl ⟨e0, z, em.trans hm⟩⟩
  · obtain ⟨s, hm, _⟩ := s1.mem
    obtain ⟨k, m', hk, hx, e0, em⟩ := (kept_open f st.room s1).exits (b := 9) (N := 40)
      (post := fun m' => m'.getReg 0 = 0 ∧ m'.mem = m1.mem)
      (fun m2 ⟨p, q, e, hm2⟩ => by
        obtain ⟨k, m', hk, hx, e0, em⟩ := ok_exits f p q hfr e
        exact ⟨k, m', hk, hx, e0, em.trans hm2⟩) (by decide)
    exact ⟨k, m', hk, hx, s, Or.inr (Or.inl ⟨e0, z, ok, em.trans hm⟩)⟩
  · obtain ⟨k, m', hk, hx, e0, em⟩ := code_exits f (by omega) e hfr
    refine ⟨k, m', by omega, hx, stk0, Or.inr (Or.inr ⟨?_, no⟩)⟩
    rw [e0]; rcases hc with rfl | rfl <;> decide

end

/-! ## What a successful settle did, read back from memory -/

/-- **The effects of a payout.** In the final memory, for different vault,
owner-destination and treasury accounts:
the vault lost `pay`, the owner gained `pay - fee`, the treasury gained
`fee`; the three balances add up to what they were; the fee is at most 2%
of `pay`, and 0 for the owner; and every other byte of every account
record reads as before. -/
theorem settle_effects (cfg : MemCfg) (s : ByteArray) {M : Memory} {b : ByteArray}
    {v o t pay basis isOwner bps : Nat} (rv : Rec M b v) (ro : Rec M b o) (rt : Rec M b t)
    (hvo : Apart v o) (hvt : Apart v t) (hot : Apart o t) (hp : pay ≤ lam b v) (hbp : basis ≤ pay)
    (ok : Payable b v o t pay (feeOf isOwner bps basis)) :
    let fee := feeOf isOwner bps basis
    let mem := onStack (settledMem M b v o t pay fee) s
    let bal (r : Nat) := mem.read? cfg (UInt64.ofNat (0x400000000 + (r + 72))) 8
    bal v = some (UInt64.ofNat (lam b v - pay)) ∧
    bal o = some (UInt64.ofNat (lam b o + (pay - fee))) ∧
    bal t = some (UInt64.ofNat (lam b t + fee)) ∧
    (lam b v - pay) + (lam b o + (pay - fee)) + (lam b t + fee) = lam b v + lam b o + lam b t ∧
    fee ≤ basis / 50 ∧ (isOwner % 2 = 1 → fee = 0) ∧
    (∀ r a k, Rec M b r → a + k ≤ 88 → 0 < k → (r + a + k ≤ v + 72 ∨ v + 80 ≤ r + a) →
      (r + a + k ≤ o + 72 ∨ o + 80 ≤ r + a) → (r + a + k ≤ t + 72 ∨ t + 80 ≤ r + a) →
      mem.read? cfg (UInt64.ofNat (0x400000000 + (r + a))) k =
        some (UInt64.ofNat (loadLE b (r + a) k))) := by
  intro fee mem bal
  have hfee : fee ≤ basis / 50 := feeOf_le _ _ _
  have balances := settled_balances hvo hvt hot rv.fit ro.fit rt.fit ok
  have read : ∀ r a k, Rec M b r → a + k ≤ 88 → 0 < k →
      mem.read? cfg (UInt64.ofNat (0x400000000 + (r + a))) k =
        some (UInt64.ofNat (loadLE (settledImg b v o t pay fee) (r + a) k)) := by
    intro r a k rr ha hk
    have w := (settled_rec rv ro rt rr pay fee).win
    have := rr.fit
    have := rr.small
    refine win_read cfg s (w.sub (by omega) (by omega) hk) (by omega) ?_ rfl
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_, by omega, hfee, fun h => feeOf_owner h _ _, ?_⟩
  · exact (read v 72 8 rv (by decide) (by decide)).trans (by rw [← balances.1])
  · exact (read o 72 8 ro (by decide) (by decide)).trans (by rw [← balances.2.1])
  · exact (read t 72 8 rt (by decide) (by decide)).trans (by rw [← balances.2.2])
  · intro r a k rr ha hk h1 h2 h3
    rw [read r a k rr ha hk, settled_frame h1 h2 h3]

/-! ## The records are the ones Milestone 2 parses -/

/-- After the entrypoint's walk, every full account record satisfies `Rec`,
in every memory layout. -/
theorem rec_of_input {M : Memory} {b : ByteArray} (inp : Input M b) {i n : Nat} (hi : i < count b)
    (hn : n ≤ count b) (full : byteAt b (recOff b i) = 255) :
    Rec (walkMem M b n) (cleared b n) (recOff b i) := by
  have h1 := recEnd_fresh_ge b (recOff b i) full
  have h2 := recOff_le inp.wf (i := i + 1) (by omega)
  have h3 : recOff b (i + 1) = recEnd b (recOff b i) := rfl
  exact ⟨inp.walk (inp.header i hi full) n hn, by rw [cleared_size]; omega,
    by rw [cleared_size]; exact inp.wf.small⟩

/-- Different full records do not overlap. -/
theorem apart_of_input {b : ByteArray} {i j : Nat} (h : i ≠ j) (fi : byteAt b (recOff b i) = 255)
    (fj : byteAt b (recOff b j) = 255) : Apart (recOff b i) (recOff b j) := by
  have e1 := recEnd_fresh_ge b (recOff b i) fi
  have e2 := recEnd_fresh_ge b (recOff b j) fj
  have h1 : recOff b (i + 1) = recEnd b (recOff b i) := rfl
  have h2 : recOff b (j + 1) = recEnd b (recOff b j) := rfl
  unfold Apart
  rcases Nat.lt_or_gt_of_ne h with c | c
  · have := recOff_mono b (show i + 1 ≤ j from c); omega
  · have := recOff_mono b (show j + 1 ≤ i from c); omega

/-! ## The hypotheses are satisfiable -/

/-- Memory with one writable input region is backed by that region's bytes. -/
theorem win_single {b : ByteArray} {o k : Nat} (h : o + k ≤ b.size) :
    Win ⟨.empty, .empty, .empty, #[⟨0, b, b.size, true, 0⟩], 0⟩ b o k := by
  have idx : ∀ j, Memory.inputIdx ⟨.empty, .empty, .empty, #[⟨0, b, b.size, true, 0⟩], 0⟩ j = 0 := by
    intro j
    by_cases c : j < b.size <;> simp [Memory.inputIdx, List.findIdx?_toArray, List.findIdx?_cons, c]
  refine ⟨⟨0, b, b.size, true, 0⟩, by rw [idx]; rfl, rfl, Nat.zero_le _, by simpa using h, ?_⟩
  intro j _ _
  exact ⟨by rw [idx, idx], rfl⟩

theorem zeros_size (n : Nat) : (Bytes.zeros n).size = n := Array.size_replicate

/-- Vault, owner destination and treasury at offsets 0, 88 and 176, holding
3 SOL, 1 SOL and 2 SOL. -/
def witnessImg : ByteArray :=
  storeLE (storeLE (storeLE (Bytes.zeros 264) 72 3000000000 8) 160 1000000000 8) 248 2000000000 8

/-- The handler's locals, for a frame at `0x2000`. -/
def witnessStack : ByteArray :=
  storeLE (storeLE (storeLE (storeLE (storeLE (storeLE (storeLE (Bytes.zeros 16384)
    (8192 - 2720) 0x400000000 8) (8192 - 2712) 3000000000 8) (8192 - 2704) 1 8)
    (8192 - 2688) 0 8) (8192 - 2680) 0 8) (8192 - 2672) 0x4000000b0 8) (8192 - 2664) 0 8

def witnessMem : Memory := ⟨.empty, .empty, .empty, #[⟨0, witnessImg, witnessImg.size, true, 0⟩], 0⟩

/-- **Not vacuous.** A keeper settles 3 SOL at 10 bps with 0.00189 SOL rent:
all hypotheses of `settle_block`, `settle_exits` and `settle_effects` hold
together, and the fee is 2998106 lamports. -/
theorem settle_start_exists : ∃ m : Machine,
    SettleStart 8192 16384 0 88 176 0 1 0 0 1893120 10
      [⟨0, 0, 0, 0, 0x200001000, 4016⟩] witnessMem witnessImg m ∧
    ¬ Closes 1 0 0 ∧ Apart 0 88 ∧ Apart 0 176 ∧ Apart 88 176 ∧
    feeOf 0 10 (3000000000 - 1893120) = 2998106 ∧ lam witnessImg 0 = 3000000000 ∧
    Payable witnessImg 0 88 176 (3000000000 - 1893120) 2998106 := by
  have size : witnessImg.size = 264 := by simp [witnessImg, zeros_size]
  have lv : lam witnessImg 0 = 3000000000 := by decide +kernel
  have recs : ∀ r, r + 88 ≤ 264 → Rec witnessMem witnessImg r := fun r h =>
    ⟨win_single (by omega), by omega, by omega⟩
  let m0 : Machine := ⟨Vector.replicate 16 0, 2460, [⟨0, 0, 0, 0, 0x200001000, 4016⟩],
    onStack witnessMem witnessStack⟩
  refine ⟨((((m0.setReg 10 0x200002000).setReg 9 0x400000058).setReg 7 1893120).setReg 6 10), ?_,
    by decide, Or.inl (by decide), Or.inl (by decide), Or.inl (by decide), by decide, lv,
    payable_of_distinct (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)⟩
  refine ⟨⟨by decide, by decide, by decide⟩, by decide, recs 0 (by decide), recs 88 (by decide),
    recs 176 (by decide), rfl, rfl, by simp [sbpf], by simp [sbpf], by simp [sbpf], by simp [sbpf],
    witnessStack, rfl, by simp [witnessStack, zeros_size], ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals
    rw [slot_toNat]
    simp only [witnessStack]
    repeat
      first
      | rw [loadLE_storeLE_self _ _ _ _ (by simp [zeros_size]) (by decide)]
      | rw [loadLE_storeLE_disjoint _ _ _ _ _ _ (by decide)]
  exact lv.symm

end BytecodeProofs.Zappos01
