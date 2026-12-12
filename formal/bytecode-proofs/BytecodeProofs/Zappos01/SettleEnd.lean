-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.FullInput
import BytecodeProofs.Zappos01.SettleEntry

/-!
# ZAPPOS01 `SettleSolToOwner`, from the entrypoint to the exit

`settle_sol_to_owner`: every run of the pinned program on an instruction
with tag 4, from `Program.initState`, makes no CPI, and if it returns 0 then
`SettleOk` holds: who was credited, who called, and what was paid.
-/

namespace BytecodeProofs
open Svm

/-- Every position stands for some full record at or before it. -/
theorem FullInput.resolves {M : Memory} {b : ByteArray} (inp : FullInput M b) :
    ∀ j, j < count b → ∃ i, i ≤ j ∧ byteAt b (recOff b i) = 255 ∧ Zappos01.Resolves b j (recOff b i) := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro hj
    by_cases c : byteAt b (recOff b j) = 255
    · exact ⟨j, Nat.le_refl _, c, .full c⟩
    · have lt := inp.markers j hj c
      obtain ⟨i, h1, h2, h3⟩ := ih _ lt (by omega)
      exact ⟨i, by omega, h2, .dup rfl lt c h3⟩

namespace Zappos01
open Svm Svm.Sys

/-- The record at `r` of the walked input, as the handler sees it. -/
theorem acct_of_input {M : Memory} {b : ByteArray} (inp : FullInput M b) {i n : Nat} (h : i < n)
    (hn : n ≤ count b) (full : byteAt b (recOff b i) = 255) :
    Acct (walkMem M b n) (cleared b n) (recOff b i) := by
  have hl : lenAt (cleared b n) (recOff b i) = u64At b (recOff b i + 80) :=
    cleared_record b n i 80 8 full (by decide) (by omega)
  have h1 := recEnd_fresh_ge b (recOff b i) full
  have h2 := recOff_le inp.wf (i := i + 1) (by omega)
  have h3 : recOff b (i + 1) = recEnd b (recOff b i) := rfl
  refine ⟨rec_of_input inp.toInput (by omega) hn full, by rw [hl, cleared_size]; omega, ?_⟩
  intro k pos le
  rw [hl] at le
  exact inp.walk_read (inp.data i (by omega) full k pos le) n hn

/-- **What a successful `SettleSolToOwner` means.** Offsets are into the
serialized input `b`; `c`, `v`, `o`, `t` are the records behind
`accounts[1]` to `accounts[4]`, and the caller `accounts[0]` is the record at
offset 8. -/
structure SettleOk (M : Memory) (b : ByteArray) (sys : SysvarCache) (c v o t : Nat) (M' : Memory) : Prop where
  /-- At least five accounts, the first of which signed. -/
  enough : 5 ≤ count b
  args : 2 ≤ dataLen b
  signed : byteAt b 9 ≠ 0
  config : Resolves b 1 c
  vault : Resolves b 2 v
  ownerDest : Resolves b 3 o
  treasury : Resolves b 4 t
  /-- Who was allowed to call, and who is credited. -/
  checked : Checked b (dataOff b + 8 + dataLen b) c v 8 o t
  /-- What was paid: the basis is the vault's balance above the rent
  minimum for 144 bytes, computed from the rent sysvar. -/
  paid : ∃ r absent, sys.rent = some r ∧ absent ≤ 1 ∧
    (absent = 1 → 6 ≤ count b ∧ ∃ q, Resolves b 5 q ∧ keyAt b q = loadLE b (v + 128) 32 ∧
      lam b q = 0 ∧ lenAt b q = 0) ∧
    Settled (walkMem M b (min (count b) 128)) (cleared b (min (count b) 128)) v o t
      (byteAt b (dataOff b + 9)) (byteAt b (v + 226)) absent
      (if keyAt b 8 = loadLE b (v + 96) 32 then 1 else 0) (loadLE b (c + 256) 2)
      (minBalance (loadLE64 (rentBytes r) 0 8) (loadLE64 (rentBytes r) 8 8) 144).toNat M'

theorem settle_sol_to_owner (f : FeatureSet) (invoke : Invoker) {M : Memory} {b : ByteArray}
    (inp : FullInput M b) (hro : Constants M) (lo : 32768 ≤ M.stack.size) (hi : M.stack.size ≤ 2 ^ 32)
    (tag : tagOf b = 4) {m : Machine} (start : Start M b m) (e : InvokeCtx) :
    Runs f invoke m e fun m' _ => m'.getReg 0 = 0 →
      ∃ c v o t M' s, SettleOk M b e.sysvars c v o t M' ∧ m'.mem = onStack M' s := by
  refine Always.of_reaches (walk f inp.toInput start) fun m1 s1 => ?_
  refine run_entry f invoke inp.toInput s1 lo hi tag inp.first (fun m' h h0 => absurd h0 h) ?_
  intro m2 stk fr en
  have nle : min (count b) 128 ≤ count b := Nat.min_le_left _ _
  have enough := en.enough
  obtain ⟨i1, l1, f1, r1⟩ := inp.resolves 1 (by omega)
  obtain ⟨i2, l2, f2, r2⟩ := inp.resolves 2 (by omega)
  obtain ⟨i3, l3, f3, r3⟩ := inp.resolves 3 (by omega)
  obtain ⟨i4, l4, f4, r4⟩ := inp.resolves 4 (by omega)
  have A := fun {i : Nat} (h : i < min (count b) 128) full => acct_of_input inp h nle full
  have small := inp.wf.small
  have fits := inp.wf.fits
  have pfit := inp.pidFits
  have hmono : recOff b (min (count b) 128) ≤ dataOff b := recOff_mono b nle
  -- reads of the walked image are reads of the input
  have same : ∀ {i a k : Nat}, byteAt b (recOff b i) = 255 → 1 ≤ a → a + k ≤ 10336 →
      loadLE (cleared b (min (count b) 128)) (recOff b i + a) k = loadLE b (recOff b i + a) k :=
    fun full h1 h2 => cleared_record b _ _ _ _ full h1 (by omega)
  have tail : ∀ j k, dataOff b ≤ j → loadLE (cleared b (min (count b) 128)) j k = loadLE b j k :=
    fun j k h => cleared_load_ge b _ _ _ (by omega)
  have f0 : byteAt b (recOff b 0) = 255 := inp.first (by omega)
  have apart : ∀ {i j : Nat}, byteAt b (recOff b i) = 255 → byteAt b (recOff b j) = 255 →
      recOff b i = recOff b j ∨ Apart (recOff b i) (recOff b j) := by
    intro i j h1 h2
    by_cases c : i = j
    · subst c; exact Or.inl rfl
    · exact Or.inr (apart_of_input c h1 h2)
  have wflag : RWin (walkMem M b (min (count b) 128)) (cleared b (min (count b) 128)) (dataOff b + 9) 1 :=
    (inp.walk (inp.trailer.sub (o' := dataOff b + 9) (k' := 1) (by omega)
      (by have := en.data; omega) (by decide)) _ nle).rwin
  have si : SettleIn (walkMem M b (min (count b) 128)) (cleared b (min (count b) 128)) stk
      (min (count b) 128) (dataOff b + 9) (dataOff b + 8 + dataLen b) (recOff b i1) (recOff b i2) 8
      (recOff b i3) (recOff b i4) m2 := by
    refine ⟨wflag, by omega, inp.walk_read inp.pid _ nle, by omega, A (by omega) f1, A (by omega) f2,
      (A (i := 0) (by omega) f0).hdr, (A (by omega) f3).hdr, (A (by omega) f4).hdr, ?_, en.r2, en.r4,
      en.r8, en.r9, en.table 1 _ (by omega) r1, en.table 2 _ (by omega) r2, en.table 3 _ (by omega) r3,
      en.table 4 _ (by omega) r4, ?_, en.pid⟩
    · rcases apart f1 f0 with h | h
      · left; rw [h]; simp [recOff]
      · unfold Apart at h; simp only [recOff] at h; omega
    · intro h5
      obtain ⟨i5, l5, f5, r5⟩ := inp.resolves 5 (by omega)
      exact ⟨_, en.table 5 _ (by omega) r5, (A (by omega) f5).hdr⟩
  refine settle_checks f invoke en.big (by rw [Constants, walkMem_rodata]; exact hro) en.cut en.back si
    (fun m' h h0 => absurd h0 h) ?_
  intro m3 r absent size chk hr ab gone st
  refine settle_runs f invoke st en.back (A (by omega) f2) (cleared_mark inp.wf (by omega) nle f2)
    (by have := chk.vault.len; omega) (apart f2 f3) (apart f2 f4) (fun m' h h0 => absurd h0 h) ?_
  intro m4 s M' h0 hm done _
  refine ⟨_, _, _, _, M', s, ⟨by omega, en.data, en.signed, r1, r2, r3, r4, ?_, r, absent, hr, ab, ?_, ?_⟩, hm⟩
  · obtain ⟨c1, c2, ⟨c3, c4⟩, c5, ⟨c6, c7⟩, c8, c9, c10⟩ := chk
    have e0 : keyAt (cleared b (min (count b) 128)) 8 = keyAt b 8 :=
      same (i := 0) (a := 8) f0 (by decide) (by decide)
    simp only [keyAt, ownerAt, lenAt, u64At] at *
    rw [same f1 (by decide) (by decide), tail _ _ (by omega)] at c1 c2
    rw [same f1 (by decide) (by decide)] at c3 c4
    rw [same f2 (by decide) (by decide)] at c6 c7
    rw [same f2 (by decide) (by decide), tail _ _ (by omega)] at c5
    rw [same f3 (by decide) (by decide), same f2 (by decide) (by decide)] at c8
    rw [same f4 (by decide) (by decide), same f1 (by decide) (by decide)] at c9
    refine ⟨c1, c2, ⟨c3, c4⟩, c5, ⟨c6, c7⟩, c8, c9, ?_⟩
    simp only [Allowed, Keeper, byteAt, Nat.add_assoc, Nat.reduceAdd] at c10 ⊢
    rw [e0, same f2 (by decide) (by decide), same f2 (by decide) (by decide),
      same f1 (by decide) (by decide), same f1 (by decide) (by decide),
      same f1 (by decide) (by decide)] at c10
    exact c10
  · intro h
    obtain ⟨n5, q, j1, j2, j3, j4, j5⟩ := gone h
    obtain ⟨i5, l5, f5, r5⟩ := inp.resolves 5 (by omega)
    have eq5 := en.table 5 _ (by omega) r5
    have : q = recOff b i5 := by
      have := j1.symm.trans eq5
      omega
    subst this
    simp only [keyAt, lenAt, u64At, lam] at *
    rw [same f5 (by decide) (by decide), same f2 (by decide) (by decide)] at j3
    rw [same f5 (by decide) (by decide)] at j4 j5
    exact ⟨by omega, _, r5, j3, j4, j5⟩
  · have e0 : keyAt (cleared b (min (count b) 128)) 8 = keyAt b 8 :=
      same (i := 0) (a := 8) f0 (by decide) (by decide)
    have e1 : loadLE (cleared b (min (count b) 128)) (recOff b i2 + 96) 32 = loadLE b (recOff b i2 + 96) 32 :=
      same f2 (by decide) (by decide)
    have e2 : byteAt (cleared b (min (count b) 128)) (recOff b i2 + 226) = byteAt b (recOff b i2 + 226) :=
      same f2 (by decide) (by decide)
    have e3 : loadLE (cleared b (min (count b) 128)) (recOff b i1 + 256) 2 = loadLE b (recOff b i1 + 256) 2 :=
      same f1 (by decide) (by decide)
    have e4 : byteAt (cleared b (min (count b) 128)) (dataOff b + 9) = byteAt b (dataOff b + 9) :=
      tail _ _ (by omega)
    rw [e1, e2, e3, e4] at done
    simp only [e0] at done
    exact done

/-- Lamports that leave the vault and the part of them that is the fee. The
fee is always on the balance above the rent minimum. -/
def paidTotal (want status absent lamports rent : Nat) : Nat :=
  payout (Closes want status absent) lamports rent
def paidFee (isOwner bps lamports rent : Nat) : Nat := feeOf isOwner bps (lamports - rent)

/-- **Final balances.** For different accounts, whichever way the settle
went: the vault lost `paidTotal`, the treasury gained `paidFee` and the
owner the rest. -/
theorem Settled.balances {M M' : Memory} {b : ByteArray} {v o t want status absent isOwner bps rent : Nat}
    (done : Settled M b v o t want status absent isOwner bps rent M') (cfg : MemCfg) (s : ByteArray)
    (rv : Acct M b v) (ro : Rec M b o) (rt : Rec M b t) (hvo : o + 88 ≤ v ∨ v + 88 + lenAt b v ≤ o)
    (hvt : t + 88 ≤ v ∨ v + 88 + lenAt b v ≤ t) (hot : Apart o t) (len : 0 < lenAt b v) :
    let bal (r : Nat) := (onStack M' s).read? cfg (UInt64.ofNat (0x400000000 + (r + 72))) 8
    bal v = some (UInt64.ofNat (lam b v - paidTotal want status absent (lam b v) rent)) ∧
    bal o = some (UInt64.ofNat (lam b o + (paidTotal want status absent (lam b v) rent -
      paidFee isOwner bps (lam b v) rent))) ∧
    bal t = some (UInt64.ofNat (lam b t + paidFee isOwner bps (lam b v) rent)) := by
  have avo : Apart v o := by unfold Apart; omega
  have avt : Apart v t := by unfold Apart; omega
  have look : ∀ {N : Memory} {c : ByteArray} {r x : Nat}, RWin N c (r + 72) 8 → r + 88 ≤ 2 ^ 32 →
      loadLE c (r + 72) 8 = x →
      (onStack N s).read? cfg (UInt64.ofNat (0x400000000 + (r + 72))) 8 = some (UInt64.ofNat x) := by
    intro N c r x w small e
    subst e
    refine rwin_read cfg s w (by omega) ?_ rfl
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have small : ∀ {r}, Rec M b r → r + 88 ≤ 2 ^ 32 := fun h => by have := h.fit; have := h.small; omega
  have bal0 : ∀ {r}, Rec M b r → RWin M b (r + 72) 8 := fun h =>
    h.win.rwin.sub (by omega) (by omega) (by decide)
  intro bal
  cases done with
  | nothing h =>
    have hf : paidFee isOwner bps (lam b v) rent = 0 := by
      have : lam b v - rent = 0 := by unfold payout at h; split at h <;> omega
      simp [paidFee, this, feeOf]
    simp only [paidTotal, h, hf, Nat.sub_zero, Nat.add_zero]
    exact ⟨look (bal0 rv.hdr) (small rv.hdr) rfl, look (bal0 ro) (small ro) rfl, look (bal0 rt) (small rt) rfl⟩
  | kept hc h0 ok =>
    obtain ⟨h1, h2, h3, _⟩ := settle_effects cfg s rv.hdr ro rt avo avt hot (Nat.sub_le _ _)
      (Nat.le_refl _) ok
    simp only [paidTotal, payout, ite_eq_right hc]
    exact ⟨h1, h2, h3⟩
  | closed hc h0 ok =>
    have fit := rv.fit
    have img := settled_balances avo avt hot rv.hdr.fit ro.fit rt.fit ok
    obtain ⟨av, al, _⟩ := settled_acct rv ro rt (Or.inr avo) (Or.inr avt) (lam b v)
      (feeOf isOwner bps (lam b v - rent))
    have af := av.fit
    rw [al] at af
    have after : ∀ {r x}, Rec M b r → (r + 80 ≤ v + 88 ∨ v + 88 + lenAt b v ≤ r + 72) →
        loadLE (settledImg b v o t (lam b v) (feeOf isOwner bps (lam b v - rent))) (r + 72) 8 = x →
        bal r = some (UInt64.ofNat x) := by
      intro r x h out e
      have w := ((settled_rec rv.hdr ro rt h (lam b v) (feeOf isOwner bps (lam b v - rent))).win.rwin.sub
        (o' := r + 72) (k' := 8) (by omega) (by omega) (by decide))
      exact look (w.wipe (p := v + 88) (w := lenAt b v) (by rw [← al]; exact av.data _ (by omega) (Nat.le_refl _)) af)
        (small h) ((wipeImg_out af (by omega)).trans e)
    simp only [paidTotal, payout, ite_eq_left hc]
    exact ⟨after rv.hdr (by omega) img.1, after ro (by omega) img.2.1, after rt (by omega) img.2.2⟩

end Zappos01

end BytecodeProofs
