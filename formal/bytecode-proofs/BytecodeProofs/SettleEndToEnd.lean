-- SPDX-License-Identifier: AGPL-3.0-only
-- Uses lean-svm (https://github.com/asymmetric-research/lean-svm, AGPL-3.0); see NOTICE.
import BytecodeProofs.EndToEnd
import BytecodeProofs.Zappos01.SettleEnd

/-!
# `SettleSolToOwner`, end to end

`zappos01_settle_sol_to_owner`: for any transaction, any account list and any
input layout, a run of the deployed ZAPPOS01 bytes on an instruction with tag
4 makes no CPI, and if it returns success then `Settlement` holds. The
conclusions speak about the runtime's accounts (`t.accounts`), not bytes.
-/

namespace BytecodeProofs
open Svm Serialize

/-- Account position `j` of the instruction is account `a` with address `k`. -/
def IsAt (t : TxnCtx) (instr : InstrInfo) (j : Nat) (k : Pubkey) (a : Account) : Prop :=
  ∃ ia, instr.accounts[j]? = some ia ∧ t.keys[ia.indexInTxn]? = some k ∧
    t.accounts[ia.indexInTxn]? = some a

/-- Positions `i` and `j` name different accounts of the transaction. -/
def Differ (instr : InstrInfo) (i j : Nat) : Prop :=
  ∀ ia ja, instr.accounts[i]? = some ia → instr.accounts[j]? = some ja → ia.indexInTxn ≠ ja.indexInTxn

/-! ## From records to accounts -/

theorem HasAccount.read {t : TxnCtx} {instr : InstrInfo} {b : ByteArray} {i r : Nat}
    (h : HasAccount t instr b i r)
    (lam : ∀ (i : Nat) (a : Account), t.accounts[i]? = some a → a.lamports < 2 ^ 64)
    (len : ∀ (i : Nat) (a : Account), t.accounts[i]? = some a → a.data.size ≤ maxPermittedDataLength) :
    ∃ k a, IsAt t instr i k a ∧ loadLE b (r + 8) 32 = loadLE k.bytes 0 32 ∧
      loadLE b (r + 40) 32 = loadLE a.owner.bytes 0 32 ∧ loadLE b (r + 72) 8 = a.lamports ∧
      loadLE b (r + 80) 8 = a.data.size ∧
      (∀ o n, o + n ≤ a.data.size → loadLE b (r + 88 + o) n = loadLE a.data o n) ∧
      byteAt b (r + 1) = if (instr.accounts.getD i default).isSigner then 1 else 0 := by
  obtain ⟨ia, k, a, h1, h2, h3, h4⟩ := h
  have hl := lam _ _ h3
  have hd := len _ _ h3
  simp only [maxPermittedDataLength] at hd
  have hs : (AlignedRecord.header ia.isSigner ia.isWritable a.executable k a.owner a.lamports a.data.size).size
      = 88 := AlignedRecord.header_size _ _ _ _ _ _ _
  obtain ⟨hh, hdat⟩ := h4.split
  rw [hs] at hdat
  have e8 : ∀ sg w e, (ByteArray.mk #[0xff] ++ Serialize.flag sg ++ Serialize.flag w ++ Serialize.flag e ++
      zeros 4).size = 8 := by intro sg w e; simp [Serialize.flag, zeros, Bytes.size_mk]
  have sgn := (header_bytes ia.isSigner ia.isWritable a.executable k a.owner a.lamports a.data.size (by omega)).2.1
  have b1 := hh.loadLE_eq 1 1 (by rw [hs]; decide)
  unfold AlignedRecord.header at hh
  obtain ⟨hh, f5⟩ := hh.split
  obtain ⟨hh, f4⟩ := hh.split
  obtain ⟨hh, f3⟩ := hh.split
  obtain ⟨hh, f2⟩ := hh.split
  simp only [ByteArray.size_append, Pubkey.size_eq, size_u64le] at f2 f3 f4 f5
  have e8 := e8 ia.isSigner ia.isWritable a.executable
  simp only [ByteArray.size_append] at e8
  rw [e8] at f2 f3 f4 f5
  refine ⟨k, a, ⟨ia, h1, h2, h3⟩, ?_, ?_, AlignedInput.read_word f4 hl,
    AlignedInput.read_word f5 (by omega), fun o n h => hdat.loadLE_eq o n h, ?_⟩
  · exact f2.loadLE_eq 0 32 (by rw [k.size_eq]; decide)
  · exact f3.loadLE_eq 0 32 (by rw [a.owner.size_eq]; decide)
  · rw [Array.getD_eq_getD_getElem?, h1]; exact b1.trans sgn

/-- The record a position resolves to is that of the position's account. -/
theorem Carries.resolved {t : TxnCtx} {instr : InstrInfo} {b : ByteArray} (c : Carries t instr b)
    (idx : ∀ (i : Nat) (ia : InstrAccount), instr.accounts[i]? = some ia → ia.indexInTxn < 256) {j r : Nat}
    (h : Zappos01.Resolves b j r) (hj : j < instr.accounts.size) :
    ∃ i ia ja, i ≤ j ∧ i < instr.accounts.size ∧ r = recOff b i ∧ byteAt b (recOff b i) = 255 ∧
      instr.accounts[i]? = some ia ∧ instr.accounts[j]? = some ja ∧ ia.indexInTxn = ja.indexInTxn := by
  induction h with
  | @full j h =>
    have e := Array.getElem?_eq_getElem hj
    exact ⟨j, _, _, Nat.le_refl _, hj, rfl, h, e, e, rfl⟩
  | @dup j k r h lt ne _ ih =>
    obtain ⟨_, ja, ka, h1, h2, h3⟩ := (c.says j hj).dup (by rw [h]; exact ne)
    obtain ⟨i, ia, ka', a0, a1, a2, a3, a4, a5, a6⟩ := ih (by omega)
    rw [h, a5] at h2
    obtain rfl := Option.some.inj h2
    refine ⟨i, ia, ja, by omega, a1, a2, a3, a4, h1, ?_⟩
    have l1 := idx _ _ a5
    have l2 := idx _ _ h1
    have := congrArg Fin.val h3
    simp only [indexByte, Fin.ofNat] at this
    omega

theorem IsAt.same {t : TxnCtx} {instr : InstrInfo} {i j : Nat} {ia ja : InstrAccount} {k : Pubkey}
    {a : Account} (h : IsAt t instr i k a) (hi : instr.accounts[i]? = some ia)
    (hj : instr.accounts[j]? = some ja) (e : ia.indexInTxn = ja.indexInTxn) : IsAt t instr j k a := by
  obtain ⟨ia', h1, h2, h3⟩ := h
  rw [hi] at h1
  obtain rfl := Option.some.inj h1
  exact ⟨ja, hj, e ▸ h2, e ▸ h3⟩

/-- Equal 32-byte numbers are equal bytes. -/
theorem bytes_of_num {a d : ByteArray} {o n : Nat} (ha : a.size = n) (hd : o + n ≤ d.size)
    (h : loadLE a 0 n = loadLE d o n) : a = d.extract o (o + n) := by
  rw [← Bytes.le_loadLE d o n hd, ← h, Bytes.le_loadLE a 0 n (by omega), Nat.zero_add, ← ha,
    ByteArray.extract_zero_size]

theorem key_of_num {a b : Pubkey} (h : loadLE a.bytes 0 32 = loadLE b.bytes 0 32) : a = b := by
  have := bytes_of_num a.size_eq (o := 0) (n := 32) (by rw [b.size_eq]; decide) h
  rw [Nat.zero_add, show (32 : Nat) = b.bytes.size from b.size_eq.symm, ByteArray.extract_zero_size] at this
  cases a; cases b; simp only at this; subst this; rfl

theorem Zappos01.Resolves.unique {b : ByteArray} {j r s : Nat} (h : Zappos01.Resolves b j r)
    (g : Zappos01.Resolves b j s) : r = s := by
  induction h generalizing s with
  | full h =>
    cases g with
    | full _ => rfl
    | dup h' _ ne _ => exact absurd (h'.symm.trans h) ne
  | dup h _ ne _ ih =>
    cases g with
    | full h' => exact absurd (h.symm.trans h') ne
    | dup h' _ _ g => subst h; subst h'; exact ih g

/-! ## The theorem -/

/-- The seed `"cfg"`. -/
def cfgSeed : ByteArray := ⟨#[0x63, 0x66, 0x67]⟩

/-- The rent minimum for 144 bytes under the rent sysvar `r`, as the program
computes it (`minBalance_live`: 700400 lamports today). -/
def rentMinimum (r : RentSysvar) : Nat :=
  (Zappos01.minBalance (loadLE64 (rentBytes r) 0 8) (loadLE64 (rentBytes r) 8 8) 144).toNat

/-- The whole balance leaves the vault: the caller asked to close
(`data[1] = 1`) and the position is withdrawn (status 2) or gone. -/
def WantsClose (instr : InstrInfo) (va : Account) (gone : Prop) : Prop :=
  (instr.data.get! 1).toNat = 1 ∧ ((va.data.get! 138).toNat = 2 ∨ gone)

/-- The fee rate from the config, capped at 200 bps. -/
def keeperBps (ca : Account) : Nat := min (loadLE ca.data 168 2) 200

/-- Protocol fee: 0 for the owner, else the capped rate on the balance above
the rent minimum. -/
def settleFee (caller owner : Pubkey) (ca va : Account) (rent : Nat) : Nat :=
  if caller.bytes = owner.bytes then 0 else (va.lamports - rent) * keeperBps ca / 10000

/-- **Who and what a successful settle involved**, in terms of the runtime's
accounts. `pid` is the program id; `caller`, `config`, `vault`, `owner` and
`treasury` are the addresses at positions 0 to 4. -/
structure Settlement (t : TxnCtx) (instr : InstrInfo) (pid caller config vault owner treasury : Pubkey)
    (ca va oa ta : Account) : Prop where
  program : t.programKey? instr = some pid
  isCaller : ∃ a, IsAt t instr 0 caller a
  isConfig : IsAt t instr 1 config ca
  isVault : IsAt t instr 2 vault va
  isOwner : IsAt t instr 3 owner oa
  isTreasury : IsAt t instr 4 treasury ta
  signed : (instr.accounts.getD 0 default).isSigner = true
  /-- The config is the program's own `"cfg"` PDA. -/
  configOwned : ca.owner = pid
  configPda : IsPda pid.bytes #[cfgSeed] config.bytes
  configData : 176 ≤ ca.data.size ∧ loadLE ca.data 0 8 = Zappos01.configTag
  /-- The vault is the program's own account and holds a vault. -/
  vaultOwned : va.owner = pid
  vaultData : 144 ≤ va.data.size ∧ loadLE va.data 0 8 = Zappos01.vaultTag
  /-- **The credited accounts are the stored owner and the stored treasury.** -/
  ownerStored : owner.bytes = va.data.extract 8 40
  treasuryStored : treasury.bytes = ca.data.extract 136 168
  /-- **The caller is the stored owner, or a keeper** (a non-zero key in one
  of the config's three slots) of a vault whose lock byte is not 1. -/
  authorized : caller.bytes = owner.bytes ∨ ((va.data.get! 139).toNat ≠ 1 ∧ loadLE caller.bytes 0 32 ≠ 0 ∧
    (caller.bytes = ca.data.extract 40 72 ∨ caller.bytes = ca.data.extract 72 104 ∨
      caller.bytes = ca.data.extract 104 136))

/-- The limits of the runtime the theorem uses besides `EntryMemory`. -/
structure TxnLimits (t : TxnCtx) (instr : InstrInfo) : Prop where
  /-- Lamport balances are 64-bit. -/
  lamports : ∀ (i : Nat) (a : Account), t.accounts[i]? = some a → a.lamports < 2 ^ 64
  /-- A transaction has at most 256 accounts. -/
  index : ∀ (i : Nat) (ia : InstrAccount), instr.accounts[i]? = some ia → ia.indexInTxn < 256

/-- **What was paid.** `bal r` is the balance in the record at `r` when the
program returns. `gone` holds iff the program took the position account for
gone; then position 5 is the vault's stored position, empty. -/
def Paid (t : TxnCtx) (instr : InstrInfo) (b : ByteArray) (sys : SysvarCache) (caller owner : Pubkey)
    (ca va oa ta : Account) (bal : Nat → Option U64) : Prop :=
  ∃ r, sys.rent = some r ∧ ∃ gone : Prop,
    (gone → ∃ k a, IsAt t instr 5 k a ∧ k.bytes = va.data.extract 40 72 ∧ a.lamports = 0 ∧ a.data.size = 0) ∧
    ∃ total, (WantsClose instr va gone → total = va.lamports) ∧
      (¬ WantsClose instr va gone → total = va.lamports - rentMinimum r) ∧
      (Differ instr 2 3 → Differ instr 2 4 → Differ instr 3 4 →
        ∀ rv ro rt, Zappos01.Resolves b 2 rv → Zappos01.Resolves b 3 ro → Zappos01.Resolves b 4 rt →
          bal rv = some (UInt64.ofNat (va.lamports - total)) ∧
          bal ro = some (UInt64.ofNat (oa.lamports + (total - settleFee caller owner ca va (rentMinimum r)))) ∧
          bal rt = some (UInt64.ofNat (ta.lamports + settleFee caller owner ca va (rentMinimum r))))

theorem key_at {a d : ByteArray} (o hi : Nat) (e : hi = o + 32) (ha : a.size = 32) (hd : hi ≤ d.size)
    (h : loadLE a 0 32 = loadLE d o 32) : a = d.extract o hi := by
  subst e; exact bytes_of_num ha hd h

theorem bytes_of_num32 {a d : ByteArray} {n : Nat} (ha : a.size = n) (hd : d.size = n)
    (h : loadLE a 0 n = loadLE d 0 n) : a = d := by
  have := bytes_of_num ha (d := d) (o := 0) (by omega) h
  rwa [Nat.zero_add, ← hd, ByteArray.extract_zero_size] at this

theorem cfgSeed_num : loadLE cfgSeed 0 3 = 0x676663 := by decide

theorem cfg_pda {pid k : Pubkey} (h : Zappos01.CfgPda (loadLE pid.bytes 0 32) (loadLE k.bytes 0 32)) :
    IsPda pid.bytes #[cfgSeed] k.bytes := by
  obtain ⟨pb, sb, addr, p1, p2, p3, p4, p5, p6⟩ := h
  rw [← bytes_of_num32 p1 pid.size_eq p2, ← bytes_of_num32 p3 rfl (p4.trans cfgSeed_num.symm),
    ← bytes_of_num32 p5.size k.size_eq p6]
  exact p5

theorem cleared_same {b : ByteArray} {n i a k : Nat} (full : byteAt b (recOff b i) = 255) (h1 : 1 ≤ a)
    (h2 : a + k ≤ 10336) : loadLE (cleared b n) (recOff b i + a) k = loadLE b (recOff b i + a) k :=
  cleared_record b _ _ _ _ full h1 (by omega)

theorem records_far {b : ByteArray} {i j : Nat} (h : i ≠ j) (h1 : byteAt b (recOff b i) = 255)
    (h2 : byteAt b (recOff b j) = 255) :
    recOff b j + 88 ≤ recOff b i ∨ recOff b i + 88 + u64At b (recOff b i + 80) ≤ recOff b j := by
  have e1 := recEnd_fresh_ge b (recOff b i) h1
  have e2 := recEnd_fresh_ge b (recOff b j) h2
  have h1 : recOff b (i + 1) = recEnd b (recOff b i) := rfl
  have h2 : recOff b (j + 1) = recEnd b (recOff b j) := rfl
  rcases Nat.lt_or_gt_of_ne h with c | c
  · have := recOff_mono b (show i + 1 ≤ j from c); omega
  · have := recOff_mono b (show j + 1 ≤ i from c); omega

theorem records_ne {instr : InstrInfo} {i j p q : Nat} {xi xj yi yj : InstrAccount}
    (a1 : instr.accounts[i]? = some xi) (a2 : instr.accounts[j]? = some xj)
    (a3 : instr.accounts[p]? = some yi) (a4 : instr.accounts[q]? = some yj)
    (a5 : xi.indexInTxn = yi.indexInTxn) (a6 : xj.indexInTxn = yj.indexInTxn)
    (df : Differ instr p q) : i ≠ j := by
  intro h
  subst h
  rw [a1] at a2
  obtain rfl := Option.some.inj a2
  exact df _ _ a3 a4 (a5.symm.trans a6)

open Zappos01 in
/-- The accounts and payments behind `SettleOk`. -/
theorem settlement {cfg : MemCfg} {t : TxnCtx} {instr : InstrInfo} {M M' : Memory} {b s : ByteArray}
    {sys : SysvarCache} {c v o u : Nat} (inp : FullInput M b) (d : Describes instr b) (car : Carries t instr b)
    (lim : Limits t instr) (lim2 : TxnLimits t instr) (ok : SettleOk M b sys c v o u M') :
    ∃ pid caller config vault owner treasury ca va oa ta,
      Settlement t instr pid caller config vault owner treasury ca va oa ta ∧
      Paid t instr b sys caller owner ca va oa ta
        fun r => (onStack M' s).read? cfg (UInt64.ofNat (0x400000000 + (r + 72))) 8 := by
  obtain ⟨five, args, sgn, r1, r2, r3, r4, chk, r, absent, hr, ab, gone, done⟩ := ok
  have hn := d.count
  rw [hn] at five
  have pick := fun (j x : Nat) (h : Resolves b j x) hj => car.resolved lim2.index h hj
  have read := fun (i : Nat) hi (hf : byteAt b (recOff b i) = 255) =>
    ((car.says i hi).full hf).read lim2.lamports lim.accounts
  have first := inp.first (by omega)
  obtain ⟨k0, a0, at0, q01, -, -, -, -, q06⟩ := read 0 (by omega) first
  obtain ⟨i1, x1, y1, m1, l1, rfl, f1, g1, h1, e1⟩ := pick _ _ r1 (by omega)
  obtain ⟨i2, x2, y2, m2, l2, rfl, f2, g2, h2, e2⟩ := pick _ _ r2 (by omega)
  obtain ⟨i3, x3, y3, m3, l3, rfl, f3, g3, h3, e3⟩ := pick _ _ r3 (by omega)
  obtain ⟨i4, x4, y4, m4, l4, rfl, f4, g4, h4, e4⟩ := pick _ _ r4 (by omega)
  obtain ⟨k1, a1, at1, q11, q12, q13, q14, q15, -⟩ := read _ l1 f1
  obtain ⟨k2, a2, at2, q21, q22, q23, q24, q25, -⟩ := read _ l2 f2
  obtain ⟨k3, a3, at3, q31, q32, q33, q34, q35, -⟩ := read _ l3 f3
  obtain ⟨k4, a4, at4, q41, q42, q43, q44, q45, -⟩ := read _ l4 f4
  obtain ⟨pid, hp, hpid⟩ := car.program
  have pn := hpid.loadLE_eq 0 32 (by rw [pid.size_eq]; decide)
  rw [Nat.add_zero] at pn
  obtain ⟨c1, c2, ⟨c3, c4⟩, c5, ⟨c6, c7⟩, c8, c9, c10⟩ := chk
  simp only [keyAt, ownerAt, lenAt, u64At, lam] at *
  -- the stored keys, as bytes
  have o1 := at1.same g1 h1 e1
  have o2 := at2.same g2 h2 e2
  have o3 := at3.same g3 h3 e3
  have o4 := at4.same g4 h4 e4
  have sz1 : 176 ≤ a1.data.size := by omega
  have sz2 : 144 ≤ a2.data.size := by omega
  have v8 := q25 8 32 (by omega)
  have v40 := q25 40 32 (by omega)
  have one : ∀ (x : ByteArray) j, loadLE x j 1 = (x.get! j).toNat := fun x j => by simp [loadLE]
  have v138 : byteAt b (recOff b i2 + 88 + 138) = (a2.data.get! 138).toNat :=
    (q25 138 1 (by omega)).trans (one _ _)
  have v139 : byteAt b (recOff b i2 + 88 + 139) = (a2.data.get! 139).toNat :=
    (q25 139 1 (by omega)).trans (one _ _)
  have v0 := q25 0 8 (by omega)
  have w0 := q15 0 8 (by omega)
  have w40 := q15 40 32 (by omega)
  have w72 := q15 72 32 (by omega)
  have w104 := q15 104 32 (by omega)
  have w136 := q15 136 32 (by omega)
  have w168 := q15 168 2 (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at *
  have r0 : recOff b 0 = 8 := rfl
  rw [r0] at q01 q06
  simp only [Nat.reduceAdd] at q01 q06
  have ownerEq : loadLE k3.bytes 0 32 = loadLE a2.data 8 32 := by rw [← q31, c8, v8]
  have ownerB : k3.bytes = a2.data.extract 8 40 := key_at 8 40 rfl k3.size_eq (by omega) ownerEq
  have callB : loadLE b 16 32 = loadLE b (recOff b i2 + 96) 32 ↔ k0.bytes = k3.bytes := by
    rw [q01, v8, ← ownerEq]
    exact ⟨fun h => congrArg Pubkey.bytes (key_of_num h), fun h => by rw [h]⟩
  rw [pn, q11] at c2
  have pda := cfg_pda c2
  have keyOf : ∀ (o hi : Nat) {x}, hi = o + 32 → hi ≤ 176 → loadLE b x 32 = loadLE a1.data o 32 →
      loadLE b 16 32 = loadLE b x 32 → k0.bytes = a1.data.extract o hi :=
    fun o hi {x} h0 h2 h1 h3 => key_at o hi h0 k0.size_eq (by omega) (q01.symm.trans (h3.trans h1))
  refine ⟨pid, k0, k1, k2, k3, k4, a1, a2, a3, a4,
    ⟨hp, ⟨a0, at0⟩, o1, o2, o3, o4, ?_, key_of_num (q12.symm.trans (c1.trans pn)), pda,
      ⟨sz1, w0.symm.trans c4⟩, key_of_num (q22.symm.trans (c5.trans pn)), ⟨sz2, v0.symm.trans c7⟩, ownerB,
      key_at 136 168 rfl k4.size_eq (by omega) (q41.symm.trans (c9.trans w136)), ?_⟩, ?_⟩
  · cases z : (instr.accounts.getD 0 default).isSigner
    · rw [z] at q06; exact absurd q06 sgn
    · rfl
  · rcases c10 with h | ⟨h1, h2, h3⟩
    · exact Or.inl (callB.mp h)
    · refine Or.inr ⟨?_, q01 ▸ h2, ?_⟩
      · rw [← v139]; exact h1
      · rcases h3 with h | h | h
        · exact Or.inl (keyOf 40 72 rfl (by decide) w40 h)
        · exact Or.inr (Or.inl (keyOf 72 104 rfl (by decide) w72 h))
        · exact Or.inr (Or.inr (keyOf 104 136 rfl (by decide) w104 h))
  -- the payments
  have nle : min (count b) 128 ≤ count b := Nat.min_le_left _ _
  have dsz := d.dataLen
  have a1w : byteAt b (dataOff b + 9) = (instr.data.get! 1).toNat := d.data 1 (by omega)
  have same := fun {i a k : Nat} => @cleared_same b (min (count b) 128) i a k
  have fee : paidFee (if loadLE b 16 32 = loadLE b (recOff b i2 + 96) 32 then 1 else 0)
      (loadLE b (recOff b i1 + 256) 2) a2.lamports (rentMinimum r) =
      settleFee k0 k3 a1 a2 (rentMinimum r) := by
    unfold paidFee settleFee feeOf effectiveBps keeperBps
    rw [← w168]
    by_cases h : k0.bytes = k3.bytes
    · rw [ite_eq_left h, ite_eq_left (callB.mpr h)]; simp
    · rw [ite_eq_right h, ite_eq_right (fun x => h (callB.mp x))]
      by_cases z : loadLE b (recOff b i1 + 256) 2 = 0 <;> simp [z]
  have close : WantsClose instr a2 (absent = 1) ↔
      Closes (byteAt b (dataOff b + 9)) (byteAt b (recOff b i2 + 226)) absent := by
    unfold WantsClose Closes
    rw [a1w, show byteAt b (recOff b i2 + 226) = _ from v138, show absent % 2 = 1 ↔ absent = 1 by omega]
  refine ⟨r, hr, absent = 1, ?_, paidTotal (byteAt b (dataOff b + 9)) (byteAt b (recOff b i2 + 226)) absent
    a2.lamports (rentMinimum r), ?_, ?_, ?_⟩
  · intro h
    obtain ⟨n6, q, j1, j2, j3, j4⟩ := gone h
    obtain ⟨i5, x5, y5, m5, l5, rfl, f5, g5, h5, e5⟩ := pick _ _ j1 (by omega)
    obtain ⟨k5, a5, at5, q51, q52, q53, q54, q55, -⟩ := read _ l5 f5
    exact ⟨k5, a5, at5.same g5 h5 e5, key_at 40 72 rfl k5.size_eq (by omega)
      (q51.symm.trans (j2.trans v40)), q53.symm.trans j3, q54.symm.trans j4⟩
  · intro h
    simp only [paidTotal, payout, ite_eq_left (close.mp h)]
  · intro h
    simp only [paidTotal, payout, ite_eq_right (fun x => h (close.mpr x))]
  · intro d23 d24 d34 rv ro rt s2 s3 s4
    obtain rfl := s2.unique r2
    obtain rfl := s3.unique r3
    obtain rfl := s4.unique r4
    have n23 := records_ne g2 g3 h2 h3 e2 e3 d23
    have n24 := records_ne g2 g4 h2 h4 e2 e4 d24
    have n34 := records_ne g3 g4 h3 h4 e3 e4 d34
    have A := fun (i : Nat) (h : i < min (count b) 128) full => acct_of_input inp h nle full
    have ln := same (i := i2) (a := 80) (k := 8) f2 (by decide) (by decide)
    have bal := done.balances cfg s (A i2 (by omega) f2) (A i3 (by omega) f3).hdr (A i4 (by omega) f4).hdr
      (by unfold lenAt u64At; rw [ln]; exact records_far n23 f2 f3) (by unfold lenAt u64At; rw [ln]; exact records_far n24 f2 f4)
      (apart_of_input n34 f3 f4) (by unfold lenAt u64At; rw [ln, q24]; omega)
    simp only [lam, u64At] at bal
    rw [same f2 (by decide) (by decide), same f3 (by decide) (by decide), same f4 (by decide) (by decide),
      q23, q33, q43] at bal
    rw [← fee]
    exact bal

open Zappos01 in
/-- **ZAPPOS01 `SettleSolToOwner`, from the entrypoint to the exit.**

For every transaction, account list, duplicate pattern and memory layout, and
whatever the other programs do (`invoke`), a run of the deployed bytes on an
instruction with tag 4:

* makes only the five syscalls in `allowedKeys`, so no CPI, whether it
  succeeds, fails or runs out of compute units;
* if it exits with 0, satisfies `Settlement` (who called, who was credited)
  and `Paid` (how much), and its account memory is exactly the `M'` of
  `SettleOk`. -/
theorem zappos01_settle_sol_to_owner (f : FeatureSet) (invoke : Invoker) {cfg : SerializeCfg} {t : TxnCtx}
    {instr : InstrInfo} {M : Memory} (hM : EntryMemory cfg t instr M) (hro : Constants M)
    (lim : TxnLimits t instr) (htag : 0 < instr.data.size ∧ InstrInfo.tag instr = 4) :
    ∃ b, FullInput M b ∧ Describes instr b ∧ Carries t instr b ∧
      ∀ (cu : Nat) (r2 : U64) (e : InvokeCtx),
        (∀ ks o, Trace (prog f) (syscallHandler f (prog f).memCfg invoke)
          ((prog f).initState cu M r2).toMachine e ks o → ∀ k ∈ ks, k ∈ allowedKeys) ∧
        ∀ s' e', Svm.run (prog f) (syscallHandler f (prog f).memCfg invoke)
            ((prog f).initState cu M r2) e = .exit s' e' → s'.getReg 0 = 0 →
          (∃ c v o u M' stk, SettleOk M b e.sysvars c v o u M' ∧ s'.mem = onStack M' stk) ∧
          ∃ pid caller config vault owner treasury ca va oa ta,
            Settlement t instr pid caller config vault owner treasury ca va oa ta ∧
            Paid t instr b e.sysvars caller owner ca va oa ta
              fun r => s'.mem.read? (prog f).memCfg (UInt64.ofNat (0x400000000 + (r + 72))) 8 := by
  obtain ⟨sr, h1, h2⟩ := hM.input
  have hs : M.stack.size = stackMax := by rw [hM.stack, size_zeros]
  obtain ⟨b, inp, d, car⟩ := serialized_full h1 hM.limits h2 (by rw [hs]; decide)
  refine ⟨b, inp, d, car, fun cu r2 e => ?_⟩
  have all := settle_sol_to_owner f invoke inp hro (by rw [hs]; decide) (by rw [hs]; decide)
    ((d.tag htag.1).trans htag.2) (start_of_init f M b cu r2) e
  refine ⟨fun ks o tr => (all ks o tr).1, fun s' e' hr h0 => ?_⟩
  obtain ⟨ks, tr⟩ := run_trace hr
  obtain ⟨c, v, o, u, M', stk, ok, hm⟩ := (all ks _ tr).2 _ _ rfl h0
  have hm : s'.mem = onStack M' stk := hm
  refine ⟨⟨c, v, o, u, M', stk, ok, hm⟩, ?_⟩
  rw [hm]
  exact settlement inp d car hM.limits lim ok

end BytecodeProofs
