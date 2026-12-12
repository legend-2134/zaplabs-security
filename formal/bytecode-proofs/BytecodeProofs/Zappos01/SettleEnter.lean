-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.Zappos01.SettleChecks
import BytecodeProofs.Zappos01.Rent

/-!
# ZAPPOS01 `SettleSolToOwner`, the checks joined (pc 584 to 2460)

The rent minimum and the "position is gone" test (pc 2439 to 2459), then the
chain of all blocks of `SettleChecks.lean` up to `SettleStart`.
-/

namespace BytecodeProofs.Zappos01
open Svm Svm.Sys

section
variable (f : FeatureSet) (invoke : Invoker) {fr : Frame} {M : Memory} {stk : ByteArray}
  {e : InvokeCtx} {Q : Machine → InvokeCtx → Prop}

/-- A sixth account is there, is the stored position, and is empty: no
lamports, no data. -/
def PositionGone (M : Memory) (b stk : ByteArray) (n position : Nat) : Prop :=
  n ≠ 5 ∧ ∃ p, loadLE stk 40 8 = 0x400000000 + p ∧ Rec M b p ∧ keyAt b p = position ∧
    lam b p = 0 ∧ lenAt b p = 0

/-- pc 2439 to 2443. -/
theorem read_minimum {m : Machine} (big : Big stk) (hro : Constants M) (cut : Cut 2439 fr M stk m)
    (k : ∀ m' s, Cut 2443 fr M s m' → Big s → Kept 5528 8 8192 stk s → loadLE s 5528 8 = 0 →
      m'.getReg 7 = minBalance (m.getReg 1) (m.getReg 2) (m.getReg 3) →
      m'.getReg 6 = m.getReg 6 → m'.getReg 8 = m.getReg 8 → m'.getReg 9 = m.getReg 9 →
      Runs f invoke m' e Q) :
    Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := cut
  have lo := big.lo
  have hi := big.hi
  rcall 2439 3644
  refine min_balance_spec f invoke (F := 8192) (M := M) (stk := stk)
    (called_of_call (rest := [fr]) (by simp [sbpf, hfr]) (by simp [sbpf, hmem])
      (by simp [sbpf]; exact hr10) (by simp)) hro (by omega) hi ?_
  rintro m1 ⟨hpc, hfr1, r6, -, r8, r9, r10, s1, hmem, b1⟩ v
  simp [frameOf, sbpf] at hpc r6 r8 r9 r10 v
  rw [← r10] at hr10
  have big1 := big.below b1
  have lo := big1.lo
  have hi := big1.hi
  ralus 2440 2441
  rss 2442 5528
  generalize hs : storeLE s1 5528 _ 8 = s2
  have kp : Kept 5528 8 8192 stk s2 := by
    rw [← hs]; exact (Kept.of_below b1).store _ _ (by omega)
  exact k _ s2 ⟨by simp [sbpf, hpc], by simp [sbpf, hfr1], by simpa [sbpf] using hr10,
    by simp [sbpf]⟩ (big.kept kp) kp (by rw [← hs]; past_stores; rfl) (by simp [sbpf, v])
    (by simp [sbpf, r6]) (by simp [sbpf, r8]) (by simp [sbpf, r9])

/-- pc 2443 to 2460: is the position gone? -/
theorem check_gone {m : Machine} {b : ByteArray} {n position : Nat} (big : Big stk)
    (cut : Cut 2443 fr M stk m) (h8 : (m.getReg 8).toNat = n)
    (sixth : n ≠ 5 → ∃ p, loadLE stk 40 8 = 0x400000000 + p ∧ Rec M b p)
    (lt : loadLE stk 5496 8 = 0x200000000) (lp : loadLE stk 4192 32 = position)
    (l0 : loadLE stk 5528 8 = 0)
    (k : ∀ m' s absent, Cut 2460 fr M s m' → Big s → Kept 5528 8 8192 stk s →
      loadLE s 5528 8 = absent → absent ≤ 1 → (absent = 1 → PositionGone M b stk n position) →
      m'.getReg 6 = m.getReg 6 → m'.getReg 7 = m.getReg 7 → m'.getReg 9 = m.getReg 9 →
      Runs f invoke m' e Q) :
    Runs f invoke m e Q := by
  obtain ⟨hpc, hfr, hr10, hmem⟩ := cut
  have lo := big.lo
  have hi := big.hi
  by_cases h5 : n = 5
  · rjt 2443 2460
    exact k _ stk 0 ⟨by simp [sbpf], by simp [sbpf, hfr], by simpa [sbpf] using hr10,
      by simp [sbpf, hmem]⟩ big (Kept.refl _ _ _ _) l0 (by decide) (by simp) (by simp [sbpf])
      (by simp [sbpf]) (by simp [sbpf])
  obtain ⟨p, l40, hp⟩ := sixth h5
  have fit := hp.fit
  have small := hp.small
  rjf 2443
  rsl 2444 5496 x ex
  rw [lt] at ex
  rsl 2445 40 y ey
  rw [l40] at ey
  ralus 2446 2447 2448 2449
  rcall 2450 3840
  refine eq_spec f invoke (F := 8192) (x := keyAt b p) (y := position) (M := M) (stk := stk)
    (called_of_call (rest := [fr]) (by simp [sbpf, hfr]) (by simp [sbpf, hmem])
      (by simp [sbpf]; exact hr10) (by simp)) (by omega) hi ?_ ?_ ?_
  · have e1 : (y + 8).toNat = 0x400000000 + (p + 8) := by uint_omega
    have := Src.data (cfg := (prog f).memCfg) (stk := stk) (F := 8192)
      (hp.win.rwin.sub (o' := p + 8) (k' := 32) (by omega) (by omega) (by omega)) (by omega)
    rw [← e1] at this
    simpa [sbpf] using this
  · have := Src.stack (cfg := (prog f).memCfg) (gaps f) (M := M) (stk := stk) (F := 8192) (s := 4192)
      (k := 32) (by decide) (by omega) (by decide)
    rw [lp] at this
    have e1 : (m.getReg 10 + 18446744073709547616).toNat = 0x200000000 + 4192 := by uint_omega
    rw [← e1] at this
    simpa [sbpf] using this
  rintro m1 ⟨hpc, hfr1, r6, r7, r8, r9, r10, s1, hmem, b1⟩ v
  simp [frameOf, sbpf] at hpc r6 r7 r8 r9 r10
  rw [← r10] at hr10
  have big1 := big.below b1
  have lo := big1.lo
  have hi := big1.hi
  have l0 : loadLE s1 5528 8 = 0 := (b1.2 _ _ (by decide)).trans l0
  have none' : ∀ m2 : Machine, m2.pc = 2460 → m2.frames = [fr] → m2.getReg 10 = m1.getReg 10 →
      m2.mem = onStack M s1 → m2.getReg 6 = m1.getReg 6 → m2.getReg 7 = m1.getReg 7 →
      m2.getReg 9 = m1.getReg 9 → Runs f invoke m2 e Q := fun m2 a1 a2 a3 a4 a5 a6 a7 =>
    k m2 s1 0 ⟨a1, a2, by rw [a3]; exact hr10, a4⟩ big1 (Kept.of_below b1) l0 (by decide) (by simp)
      (a5.trans r6) (a6.trans r7) (a7.trans r9)
  by_cases c1 : keyAt b p = position
  case neg =>
    have v : (m1.getReg 0).toNat = 0 := by rw [v, flag, ite_eq_right c1]; rfl
    rjt 2451 2460
    exact none' _ (by simp [sbpf]) (by simp [sbpf, hfr1]) (by simp [sbpf]) (by simp [sbpf, hmem])
      (by simp [sbpf]) (by simp [sbpf]) (by simp [sbpf])
  have v : (m1.getReg 0).toNat = 1 := by rw [v, flag, ite_eq_left c1]; rfl
  rjf 2451
  rw [← r8] at ey
  rdl 2452 (p + 72) (hp.win.rwin.sub (o' := p + 72) (k' := 8) (by omega) (by omega) (by decide)) w ew
  by_cases c2 : lam b p = 0
  case neg =>
    have c2' : w.toNat ≠ 0 := by rw [ew]; exact c2
    rjt 2453 2460
    exact none' _ (by simp [sbpf]) (by simp [sbpf, hfr1]) (by simp [sbpf]) (by simp [sbpf, hmem])
      (by simp [sbpf]) (by simp [sbpf]) (by simp [sbpf])
  have c2' : w.toNat = 0 := ew.trans c2
  rjf 2453
  rdl 2454 (p + 80) (hp.win.rwin.sub (o' := p + 80) (k' := 8) (by omega) (by omega) (by decide)) z ez
  ralu 2455
  rss 2456 5528
  generalize hs : storeLE s1 5528 _ 8 = s2
  have kp : Kept 5528 8 8192 stk s2 := by
    rw [← hs]; exact (Kept.of_below b1).store _ _ (by omega)
  have big2 := big.kept kp
  have l1 : loadLE s2 5528 8 = 1 := by rw [← hs]; past_stores; rfl
  have lo := big2.lo
  have hi := big2.hi
  by_cases c3 : lenAt b p = 0
  · have c3' : z.toNat = 0 := ez.trans c3
    rjt 2457 2460
    exact k _ s2 1 ⟨by simp [sbpf], by simp [sbpf, hfr1], by simpa [sbpf] using hr10,
      by simp [sbpf]⟩ big2 kp l1 (by decide) (fun _ => ⟨h5, p, l40, hp, c1, c2, c3⟩) (by simp [sbpf, r6])
      (by simp [sbpf, r7]) (by simp [sbpf, r9])
  · have c3' : z.toNat ≠ 0 := by rw [ez]; exact c3
    rjf 2457
    ralu 2458
    rss 2459 5528
    generalize hs' : storeLE s2 5528 _ 8 = s3
    have kp3 : Kept 5528 8 8192 stk s3 := by rw [← hs']; exact kp.store _ _ (by omega)
    exact k _ s3 0 ⟨by simp [sbpf, hpc], by simp [sbpf, hfr1], by simpa [sbpf] using hr10,
      by simp [sbpf]⟩ (big.kept kp3) kp3 (by rw [← hs']; past_stores; rfl) (by decide) (by simp)
      (by simp [sbpf, r6]) (by simp [sbpf, r7]) (by simp [sbpf, r9])

/-- What the handler has established when it starts to move money. `c`, `v`,
`a`, `o`, `t` are the records of the config, the vault, the caller, the
owner's destination and the treasury, `p` the program id. -/
structure Checked (b : ByteArray) (p c v a o t : Nat) : Prop where
  /-- The config account belongs to the program and is its `"cfg"` PDA. -/
  configOwner : ownerAt b c = loadLE b p 32
  configKey : CfgPda (loadLE b p 32) (keyAt b c)
  config : ConfigData b c
  /-- The vault account belongs to the program and holds a vault. -/
  vaultOwner : ownerAt b v = loadLE b p 32
  vault : VaultData b v
  /-- The first credited account is the owner stored in the vault. -/
  ownerDest : keyAt b o = loadLE b (v + 96) 32
  /-- The second is the treasury stored in the config. -/
  treasury : keyAt b t = loadLE b (c + 224) 32
  /-- The caller is that owner, or a keeper of an unlocked vault. -/
  caller : Allowed b (c + 88) (keyAt b a) (loadLE b (v + 96) 32) (byteAt b (v + 227))

/-- The registers and locals at pc 584. -/
structure SettleIn (M : Memory) (b stk : ByteArray) (n w p c v a o t : Nat) (m : Machine) : Prop where
  flagWin : RWin M b w 1
  w32 : w < 2 ^ 32
  pidWin : RWin M b p 32
  p32 : p + 32 ≤ 2 ^ 32
  config : Acct M b c
  vault : Acct M b v
  callerRec : Rec M b a
  ownerDest : Rec M b o
  treasury : Rec M b t
  apart : c + 1 ≤ a + 8 ∨ a + 40 ≤ c
  r2 : (m.getReg 2).toNat = 0x400000000 + w
  r4 : (m.getReg 4).toNat = 0x200000000
  r8 : (m.getReg 8).toNat = n
  r9 : (m.getReg 9).toNat = 0x400000000 + a
  s1 : loadLE stk 8 8 = 0x400000000 + c
  s2 : loadLE stk 16 8 = 0x400000000 + v
  s3 : loadLE stk 24 8 = 0x400000000 + o
  s4 : loadLE stk 32 8 = 0x400000000 + t
  s5 : n ≠ 5 → ∃ q, loadLE stk 40 8 = 0x400000000 + q ∧ Rec M b q
  pid : loadLE stk 5472 8 = 0x400000000 + p

/-- pc 584 to 2460. Either the program exits with a nonzero value, or it
reaches the settlement with everything in `Checked`. -/
theorem settle_checks {m : Machine} {b : ByteArray} {n w p c v a o t : Nat} (big : Big stk)
    (hro : Constants M) (cut : Cut 584 fr M stk m) (back : fr.pc = 4016)
    (i : SettleIn M b stk n w p c v a o t m)
    (bad : ∀ m' : Machine, m'.getReg 0 ≠ 0 → Q m' e)
    (k : ∀ m' r absent size, Checked b p c v a o t → e.sysvars.rent = some r → absent ≤ 1 →
      (absent = 1 → n ≠ 5 ∧ ∃ q, loadLE stk 40 8 = 0x400000000 + q ∧ Rec M b q ∧
        keyAt b q = loadLE b (v + 128) 32 ∧ lam b q = 0 ∧ lenAt b q = 0) →
      SettleStart 8192 size v o t
        (if keyAt b a = loadLE b (v + 96) 32 then 1 else 0) (byteAt b w) (byteAt b (v + 226)) absent
        (minBalance (loadLE64 (rentBytes r) 0 8) (loadLE64 (rentBytes r) 8 8) 144).toNat
        (loadLE b (c + 256) 2) [fr] M b m' →
      Runs f invoke m' e Q) :
    Runs f invoke m e Q := by
  refine check_config f invoke big hro cut back i.config.hdr i.flagWin i.w32 i.r2 i.r4 i.s1 i.pid
    i.pidWin i.p32 bad ?_
  intro m1 k1 c1 g1 e1 l1 l1' f1 f2 a6 a7 a8 a9
  have T1 : ∀ s j, s + j ≤ 5480 → loadLE k1 s j = loadLE stk s j := fun s j h =>
    e1.same _ _ (by omega) (by omega)
  refine check_vault_program f invoke g1 c1 back i.vault.hdr i.pidWin i.p32 a6 (by rw [a7]; exact i.r4)
    ((T1 _ _ (by decide)).trans i.s2) bad ?_
  intro m2 k2 c2 g2 e2 l2 f3 b7 b8 b9
  refine read_vault f invoke g2 c2 back i.vault b7 bad ?_
  intro m3 k3 c3 g3 e3 vd p1 p2 p3 p4 d7 d8 d9
  refine compare_owner f invoke g3 c3 i.callerRec (by rw [d9, b9, a9]; exact i.r9) p1 ?_
  intro m4 k4 c4 g4 e4 q1 v0 h9 h7 h8
  have tab4 : ∀ s j, s + j ≤ 4096 → loadLE k4 s j = loadLE stk s j := fun s j h =>
    (e4.same _ _ (by omega) (by omega)).trans ((e3 _ _ (by omega)).trans
      ((e2.same _ _ (by omega) (by omega)).trans (T1 _ _ (by omega))))
  have up4 : ∀ s j, 5480 ≤ s → s + j ≤ 5512 → loadLE k4 s j = loadLE k2 s j := fun s j h h' =>
    (e4.same _ _ (by omega) (by omega)).trans (e3 _ _ (by omega))
  refine read_config f invoke g4 hro c4 back i.config i.callerRec i.apart
    ((up4 _ _ (by decide) (by decide)).trans ((e2.same _ _ (by decide) (by decide)).trans l1'))
    ((e4.same _ _ (by decide) (by decide)).trans p1) ((e4.same _ _ (by decide) (by decide)).trans p4)
    h9 bad ?_
  intro m5 k5 c5 g5 e5 cd al o1 o2 o3 bps n8
  have tab5 : ∀ s j, s + j ≤ 4096 → loadLE k5 s j = loadLE stk s j := fun s j h =>
    (e5 _ _ (by omega)).trans (tab4 _ _ h)
  have t5 : loadLE k5 5496 8 = 0x200000000 :=
    (e5 _ _ (by decide)).trans ((up4 _ _ (by decide) (by decide)).trans l2)
  refine check_owner_dest f invoke g5 c5 back i.ownerDest t5 ((tab5 _ _ (by decide)).trans i.s3)
    ((e5 _ _ (by decide)).trans q1) bad ?_
  intro m6 k6 c6 g6 e6 dest r9 s7 s6 s8
  refine check_treasury f invoke g6 c6 back i.treasury ((e6.2 _ _ (by decide)).trans t5)
    ((e6.2 _ _ (by decide)).trans ((tab5 _ _ (by decide)).trans i.s4))
    ((e6.2 _ _ (by decide)).trans o3) s7 bad ?_
  intro m7 k7 c7 g7 e7 tre l7 u6 u8 u9
  have o2' : loadLE k7 5472 8 = 0x400000000 + v :=
    (e7.same _ _ (by decide) (by decide)).trans ((e6.2 _ _ (by decide)).trans (o2.trans (by
      rw [h7, d7]; exact b7)))
  refine read_rent f invoke g7 c7 i.vault.hdr o2' ?_
  intro m8 k8 r c8 g8 hr e8 l8 x1 x2 x3 x6 x8 x9
  refine read_minimum f invoke g8 hro c8 ?_
  intro m9 k9 c9 g9 e9 l9 y7 y6 y8 y9
  have low : ∀ s j, s + j ≤ 4360 → loadLE k9 s j = loadLE k5 s j := fun s j h =>
    (e9.same _ _ (by omega) (by omega)).trans ((e8 _ _ (by omega)).trans
      ((e7.same _ _ (by omega) (by omega)).trans (e6.2 _ _ (by omega))))
  have up : ∀ s j, 5488 ≤ s → s + j ≤ 5520 → loadLE k9 s j = loadLE k5 s j := fun s j h h' =>
    (e9.same _ _ (by omega) (by omega)).trans ((e8 _ _ (by omega)).trans
      ((e7.same _ _ (by omega) (by omega)).trans (e6.2 _ _ (by omega))))
  have tab9 : ∀ s j, s + j ≤ 4096 → loadLE k9 s j = loadLE stk s j := fun s j h =>
    (low _ _ (by omega)).trans (tab5 _ _ h)
  have h8 : (m9.getReg 8).toNat = n := by
    rw [y8, x8, u8, s8, n8, h8, d8, b8, a8]; exact i.r8
  refine check_gone f invoke (position := loadLE b (v + 128) 32) g9 c9 h8 (fun h => by
      rw [tab9 _ _ (by decide)]; exact i.s5 h) ((up _ _ (by decide) (by decide)).trans t5)
    ((low _ _ (by decide)).trans ((e5 _ _ (by decide)).trans ((e4.same _ _ (by decide) (by decide)).trans p2)))
    l9 ?_
  intro m10 k10 absent c10 g10 e10 l10 ab1 gone z6 z7 z9
  refine k m10 r absent k10.size ⟨f1, f2, cd, f3, vd, dest, tre, al⟩ hr ab1 (fun h => ?_) ?_
  · obtain ⟨n5, q, j1, j2⟩ := gone h
    exact ⟨n5, q, (tab9 _ _ (by decide)).symm.trans j1, j2⟩
  · have keep : ∀ s j, s + j ≤ 8192 → s + j ≤ 5528 → loadLE k10 s j = loadLE k9 s j := fun s j h h' =>
      e10.same _ _ h (Or.inl h')
    refine ⟨⟨by decide, by have := g10.lo; omega, g10.hi⟩, by simp [maxCallDepth], i.vault.hdr, i.ownerDest,
      i.treasury, c10.pc, c10.frames, c10.r10, by rw [z9, y9, x9, u9]; exact r9, ?_,
      by rw [z6, y6, x6, u6, s6]; exact bps, k10, c10.mem, rfl, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [z7, y7, show m8.getReg 1 = loadLE64 (rentBytes r) 0 8 from UInt64.toNat_inj.mp
          (x1.trans (loadLE64_toNat _ _ 8 (by decide)).symm),
        show m8.getReg 2 = loadLE64 (rentBytes r) 8 8 from UInt64.toNat_inj.mp
          (x2.trans (loadLE64_toNat _ _ 8 (by decide)).symm),
        show m8.getReg 3 = 144 from UInt64.toNat_inj.mp x3]
    · rw [slot_toNat, keep _ _ (by decide) (by decide), e9.same _ _ (by decide) (by decide),
        e8 _ _ (by decide)]
      exact o2'
    · rw [slot_toNat, keep _ _ (by decide) (by decide), e9.same _ _ (by decide) (by decide)]
      exact l8
    · rw [slot_toNat, keep _ _ (by decide) (by decide), up _ _ (by decide) (by decide), o1, v0,
        flag_toNat]
    · rw [slot_toNat, keep _ _ (by decide) (by decide), e9.same _ _ (by decide) (by decide),
        e8 _ _ (by decide)]
      exact l7
    · rw [slot_toNat, keep _ _ (by decide) (by decide), up _ _ (by decide) (by decide),
        e5 _ _ (by decide), up4 _ _ (by decide) (by decide), e2.same _ _ (by decide) (by decide)]
      exact l1
    · rw [slot_toNat, keep _ _ (by decide) (by decide), up _ _ (by decide) (by decide),
        e5 _ _ (by decide), e4.same _ _ (by decide) (by decide)]
      exact p3
    · rw [slot_toNat]; exact l10

end

end BytecodeProofs.Zappos01
