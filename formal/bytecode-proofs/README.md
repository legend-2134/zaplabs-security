# ZapLabs bytecode proofs (sBPF v3, Lean 4.36.0)

Theorems about the **compiled, deployed bytes** of ZapLabs programs, stated
against [lean-svm](https://github.com/asymmetric-research/lean-svm)'s
executable model of the Solana runtime (ELF loader, static verifier, sBPF
interpreter). This is not a model of our Rust source. Lean's kernel checks
each proof, and `check.sh` re-checks the exported theorems with two
independent kernels (`leanchecker`, `nanoda_bin`).

**License: AGPL-3.0-only** (see `LICENSE` and `NOTICE` for the lean-svm attribution), because this package imports
lean-svm. The folder stands alone: it imports no other ZapLabs code, and
no ZapLabs code imports it. The only ZapLabs material in it is the two
binaries in `bin/` and their disassembly notes.

## Pinned inputs

| | file | bytes | SHA-256 |
|---|---|---|---|
| ZAPPOS01 (live vault) | `bin/zappos01.so` | 44,120 | `cbb99ca84486440ca19bb0ca0573457a1138b892fe62413b946ca698d9dfd851` |
| ZAPPOL01 (staged) | `bin/zappol01.so` | 45,480 | `4d30ecfd30177d5a40de1eadec4f44cdf2fa1109286ff4cd5c82bf3edee483c2` |

* **ZAPPOS01:**
  * This is the programdata ELF of `BFsp8HhY7QvnVm9kpCgvBeJ4VmGXhxCjzbehcq22NEws`: upgrade authority none, last deployed in slot 478,249,188.
  * `solana program dump` returns 44,848 bytes. The ELF ends at byte 44,120 (that is where the section headers end), and the remaining 728 bytes are the zero padding from `--max-len`.
  * `./check.sh --onchain` checks this against mainnet using a read-only RPC.
* **ZAPPOL01** is the staged v1.1 build. It is not deployed.
* Both files are sBPF v3 (`e_flags = 3`, strict ELF layout).
* **lean-svm** is pinned to `23b1d07a9cd7` (main, 2026-12-09) in `lake-manifest.json`.
  * lean-svm itself pins `nightly-2026-11-17`. Its `SvmSpec` and `SvmProof` libraries build cleanly on `leanprover/lean4:v4.36.0` at both `23b1d07` and the older `61170a60b7ce`.
* **Data generation:** `scripts/gen.py` writes `BytecodeProofs/*/Elf.lean` from `bin/*.so` after checking `bin/SHA256SUMS`. `--check` fails if either Lean file no longer matches its binary.

## Theorems (Milestone 1)

Every theorem is stated over `prog f := loaded.toProgram f false`, the program the VM runs, for every `FeatureSet f`.

| theorem | statement |
|---|---|
| `Zappo{s,l}01.load` | `Svm.Elf.load cfg elf = .ok loaded` for every loader config admitting v3 |
| `Zappo{s,l}01.load_configFor` | the same for `Elf.configFor f deploy`, every feature set, both deploy modes |
| `Zappo{s,l}01.verify_ok` | `Svm.verify (loaded.toProgram f deploy) = .ok ()`, every `f`, both modes |
| `Zappo{s,l}01.deployable_ok` | `Svm.deployable f elf true current = true`, including the SIMD-0500 v3-only rule |
| `Zappol01.dispatch_rejects` | from pc 2438, any tag outside {0,1,2,3} gives `r0 = 0x3_0000_0000` (InvalidInstructionData) after 7 instructions; no syscall, no store, memory unchanged |
| `Zappol01.entry_rejects_unknown_tag` | entry (pc 2342) to exit, 0 accounts, any data length ≥ 1, any tag ∉ {0,1,2,3}: 28 instructions, InvalidInstructionData, memory unchanged |
| `Zappol01.run_rejects_unknown_tag` | the same through `Svm.run`, under every syscall handler, with exactly 28 CUs used |
| `Zappol01.run_concrete_tag09` | a concrete run from `Program.initState` with 200,000 CUs on the serialized input for 0 accounts and data `[0x09]`; exits with InvalidInstructionData |
| `Zappos01.settle_unsigned_rejects` | from the `SettleSolToOwner` handler (pc 579), ≥5 accounts, non-empty `rest`, `accounts[0].is_signer = 0`: 26 instructions to exit with `MissingRequiredSignature`, memory unchanged, no syscall (so no CPI or lamport move) |
| `Zappos01.run_settle_unsigned_rejects` | the same through `Svm.run`, under every syscall handler |

## Theorems (Milestone 2): entrypoint to exit, every input

`EndToEnd.lean` states these on the runtime's own objects. `EntryMemory cfg t instr M` says that `M` holds what lean-svm's `serializeParameters` writes for instruction `instr`, with a zeroed stack. They hold for every `FeatureSet`, every syscall handler, any number of accounts up to the runtime's 255, any duplicate pattern, and every input layout `cfg`.

| theorem | statement |
|---|---|
| `zappol01_unknown_tag` | no data, or first byte outside 0..3: exits with InvalidInstructionData within `28 n + 41` instructions; pc 2118 (the only CPI) is never reached |
| `zappos01_unknown_tag` | no data, or first byte above 10: exits with InvalidInstructionData within `28 n + 107` instructions; pc 3807 (the only CPI) is never reached |
| `zappos01_unsigned` | `accounts[0]` missing or not a signer: **every** instruction exits with a non-zero error; pc 3807 is never reached |
| `zappos01_unsigned_missing_signature` | the same, when the handler's length guards pass: the error is MissingRequiredSignature, for all 11 tags |
| `serialized_input` | every successful `serializeParameters` (aligned ABI) yields the well-formed input the other theorems use |
| `Input.lamports_unchanged`, `Input.record_unchanged` | lamports, key, owner, flags, data length and data of every account read the same at exit |
| `unsigned_settle_exists` | the hypotheses can be met: an unsigned settle on the mainnet layout |

**Memory is not literally untouched.** Pinocchio's deserializer zeroes the borrow marker (the first byte, `0xff`) of each of the first 128 full account records, and stores account pointers on the stack. So "zero memory writes" is false whenever an account is passed. The theorems give the exact final memory instead: `walkMem` (those marker bytes cleared, nothing else) plus some stack.

**Layouts.** `virtual_address_space_adjustments`, `account_data_direct_mapping` and `direct_account_pointers_in_program_input` are all active on mainnet (read by RPC on 2026-12-11), so the input is not one flat buffer there. The proofs describe memory by the windows the program touches (`Win`), and `Serializer.lean` proves those windows exist in every layout.

**Where "unsigned" goes.** Nine handlers branch to pc 1124 directly, and tag 7 does so after checking `data[1] ≤ 1`. Tag 1 (UpdateConfig) has no jump to 1124: it loads error index 7 at pc 413 and jumps to the shared return at 1655. The result is the same error.

| tag | handler pc | accounts ≥ | data ≥ (with tag) |
|---|---|---|---|
| 0 | 369 | 7 | 3 |
| 1 | 411 | 7 | 3 |
| 2 | 1021 | 4 | 130 |
| 3 | 710 | 6 | 9 |
| 4 (settle) | 579 | 5 | 2 |
| 5 | 925 | 7 | 10 |
| 6 | 481 | 6 | 1 |
| 7 | 573 | 2 | 2 |
| 8 | 807 | 9 | 3 |
| 9 | 872 | 3 | 1 |
| 10 | 732 | 3 | 1 |

Fewer accounts or bytes give InvalidInstructionData instead, also before any CPI (`unsignedIndex` in `Zappos01/Main.lean`).

Files: `Input.lean` (the walk and its memory), `Step.lean` (symbolic steps), `*/Code.lean` (instruction lemmas, generated by `scripts/GenCode.lean`), `*/Entry.lean` (loop invariants), `Zappos01/Handlers.lean` (dispatch and signer checks), `*/Main.lean`, `Serializer.lean`, `EndToEnd.lean`.

`ExitsIn` is lean-svm's metering-free execution relation: it reaches the outermost `exit` and executes no syscall. `ExitsIn.run` links it to `Svm.run`.

### How the kernel checks 45 KB of bytecode

The kernel walks `ByteArray`s cell by cell, and `Array.extract` is quadratic. Two consequences:
* `decide` on `Elf.load … = …` with a 45 KB literal runs out of memory (8 GB).
* So does `decide` on lean-svm's `verify`, which is also well-founded recursion.

What we do instead:
1. **Store the file as one `Nat`.** It is one natural-number literal, and `natByteArray len n` rebuilds the bytes. `Bytes.lean` proves that every load of the pinned bytes equals `Nat` arithmetic, which the kernel does with GMP.
2. **Re-run the verifier on fuel.** `Load.lean` re-states lean-svm's verifier as structural recursion on fuel. Its per-instruction check `vInstr` is lean-svm's `verifyInstr` body, and `verifyInstr_eq` proves them equal by `rfl`. `verify_of_vFrom` proves that a fuel run that accepts implies `Svm.verify p = .ok ()`.
3. **Check the headers with `decide +kernel`.** That covers the version, the strict-peek layout and the entry point. `load_strict_v3` lifts those facts to `Elf.load` for every config.

The full check runs every instruction word of both programs through the verifier in about 20 s per program. No step uses `native_decide` or `Lean.ofReduceBool`.

## Reproduce

    ./check.sh            # gen --check, lake build, sorry/axiom scan, axiom audit, settle runs, leanchecker, nanoda
    ./check.sh --onchain  # also compares ZAPPOS01 against mainnet programdata

`check.sh` runs at most 4 Lean jobs at once (`LEAN_NUM_THREADS`; Lake has no `-j` flag) and refuses to start with less than 8 GiB of RAM available (`CHECK_MIN_FREE_GIB`). A bare `lake build` has neither limit, so use `LEAN_NUM_THREADS=4 lake build` on a shared machine.

Output from the last run, with all of this package's modules rebuilt and lean-svm already built: 5 min 54 s, 4.6 GiB peak for the whole process tree:

    axioms: 62 theorems, only propext / Classical.choice / Quot.sound
    settle runs: 36 as expected
    export: 2681658 lines
    leanchecker: Lean default kernel accepts the solution
    nanoda:      Checked 16481 declarations with no typechecker errors, 1 pretty printer errors
    onchain: ZAPPOS01 programdata = bin/zappos01.so + 728 zero bytes
    check: all claims verified

On the nanoda line:
* The "pretty printer error" is nanoda's own `Unable to print axioms` message. It is not a typechecking result.
* The config sets `unpermitted_axiom_hard_error`, so an axiom outside the three standard ones would have failed the run.
* nanoda needs a large native stack for the verifier term, so `check.sh` raises `ulimit -s` for it.

## Disassembly map

PCs are instruction indices: byte offset in `.text` divided by 8. Branch
targets come from lean-svm's `decode .v3`.

### ZAPPOL01 (`4d30ecfd`, 5,556 words, entry pc 2342)

Totals: 46 `exit`, 281 internal calls, 374 conditional branches, 140 `lddw`.

**Syscalls.** Each syscall has exactly one call site:
* `sol_invoke_signed_c` (the only CPI) at pc 2118, inside the function at 2011.
  * It is called from 1791, 4105, 4236, 4289 and 4338.
* `sol_try_find_program_address` at 2176.
* `sol_create_program_address` at 2132.
* `sol_get_rent_sysvar` at 3699.
* `sol_get_clock_sysvar` at 5054.
* `sol_log_` at 2336 and 2340, and `abort` at 5027.
* `sol_mem{cmp,cpy,set}_` at 5095, 5101 and 5106.

**(a) Input guards.** pinocchio's deserializer is inlined into the dispatcher:

| pcs | what |
|---|---|
| 2342–2344 | read `num_accounts` from `[r1+0]`; if 0, jump to 2420 |
| 2345–2388 | loop A: at most 128 accounts into the stack array at `r10-0x838`; dup marker `0xff`/index, `data_len` at `+0x50`, stride `0x58 + data_len + 10240`, rounded up to 8, then `+8`; overflow exits go to 4683 (`abort`) |
| 2389–2417 | loop B: skip accounts beyond 128 (same stride and guards) |
| 2418–2423 | final overflow guard; zero-accounts setup |
| 2424–2433 | read `data_len`, guard `16 + data_len` overflow; `data_len == 0` goes to 2597 |

**(b) Dispatch, 4 opcodes only:**

| pc | condition | target |
|---|---|---|
| 2438 | | `ldxb r1, [data+0]` (the tag) |
| 2439 | tag 3, `CompoundFees` | 2596: requires empty `rest`, then the call at 2607 |
| 2440 | tag 1, `Observe` | 2483 |
| 2441 | tag 2, `CrankReprice` | 2518 |
| 2442 | not 0 | 2597 |
| | tag 0, `InitPolPool` | falls through to 2443 |
| 2597–2599 | | `lddw r0, 0x3_0000_0000; exit` (InvalidInstructionData) |

**(c) Checks before the first call or syscall in each handler:**

| tag | pcs | checks | first call |
|---|---|---|---|
| 0 | 2443–2456 | `accounts ≥ 20` (`r7`), `rest == 17`; `payer.is_signer` (2449) and `is_writable` (2451); `genesis.is_signer` (2454) and `is_writable` (2456) | 2464 |
| 1 | 2483–2484 | `accounts ≥ 2`, `rest == 0` | 2489 |
| 2 | 2518 | `rest == 0` | 2526 |
| 3 | 2596 | `rest == 0` | 2607 |

### ZAPPOS01 (`cbb99ca8`, 5,403 words, entry pc 3920)

Totals: 39 `exit`, 327 internal calls, 657 conditional branches, 145 `lddw`.

**Syscalls.** Each syscall has exactly one call site:
* `sol_invoke_signed_c` (the only CPI) at pc 3807, inside the function at 3693.
  * It is called from 158, 212 and 334 (helper function 55, which creates the PDA account) and from 2656 and 3343 (inside `process_instruction`).
* `sol_try_find_program_address` at 3824.
* `sol_get_rent_sysvar` at 4200.
* `sol_get_clock_sysvar` at 4159.
* `sol_log_` at 3914 and 3918, and `abort` at 4132.
* `sol_mem{cmp,cpy,set}_` at 4237, 4243 and 4248.

**(a) Input guards** (the entrypoint, not inlined):

| pcs | what |
|---|---|
| 3920–3922 | read `num_accounts` from `[r1+0]`; if 0, jump to 3998 |
| 3923–3966 | loop A: at most 128 accounts into the stack array at `r10-0x1000` (back edge at 3966) |
| 3967–3995 | loop B: skip accounts beyond 128 (back edge at 3995) |
| 3996–3997 | final overflow guard |
| 3998–4001 | zero-accounts setup |
| 4002–4015 | read `data_len`, overflow guard at 4010, build the data and program-id pointers |
| 4016 | `call process_instruction`, which is pc 337 |
| | 14 overflow branches go to 4131, then `abort` at 4132 |
| 4017–4022 | `Ok` is returned as `r0 = 26`; then `exit 0` |
| 4023–4047 | pinocchio error index to builtin code (index 7 goes to 4116, `0x8_0000_0000`) |

**(b) Dispatch** in `process_instruction`, which starts at pc 337 with r2 = accounts, r3 = count, r4 = data, r5 = data length:
* 343: `data_len == 0` goes to 1655 (InvalidInstructionData).
* 345: reads the tag.
* 346–368: 11 tags, `10,1,2,3,4,5,6,7,8,9,0`. Anything else goes to 1655.
* 1655–1657: the shared error return, `r0 = index`, `r1 = custom`.

**(c) Signer checks before the first call:**
* 1124 is the `MissingRequiredSignature` block. Ten branches lead there: 373, 484, 583, 721, 735, 811, 875, 929, 1025 and 1093, one for each signer-gated handler.
* Settle (tag 4) runs 579–583:
  * 579: `accounts ≥ 5`;
  * 580: `rest ≠ ∅`;
  * 581–583: `accounts[0].is_signer`.
  * The first call follows at 591, which is `assert_config_pda`.

## Theorems (Milestone 3): the settle fee and the lamport moves

Settle (tag 4) makes no CPI. There is no separate "sovereign exit" instruction: the zero-fee case is `caller == owner || fee_bps == 0` inside settle.

These theorems cover pc 2460 to 2710 of ZAPPOS01, for every `FeatureSet` and all 64-bit amounts. Subtraction saturates at 0:
* `payout = if closes then total else total - rent`
* `basis = total - rent`
* `fee = if is_owner or bps = 0 then 0 else basis * min bps 200 / 10000`

| theorem | pcs | statement |
|---|---|---|
| `mul_spec` | 4251-4293 | the compiler's 128-bit multiply is exact modulo 2^128, for all inputs |
| `div_spec` | 4326-4594 | the compiler's 128-bit divide gives the exact quotient, for any numerator and any divisor from 1 to 2^32 - 1 (settle divides by 10000) |
| `fee_zero_branch` | 2511-2519 | the fee is 0 when the caller is the vault owner or `fee_bps = 0`; otherwise control goes to the fee computation |
| `fee_cap` | 2520-2521 | the rate used is `min(fee_bps, 200)` |
| `fee_muldiv` | 2522-2529 | `fee = basis * rate / 10000`, rounded down, with no overflow |
| `fee_spec` | 2511-2529 | the three above as one block |
| `feeOf_le`, `feeOf_owner` | | `fee <= basis / 50` (2%); the owner's fee is 0 |
| `move_vault` | 2530-2548 | vault lamports := total - payout |
| `move_owner` | 2549-2565, 2688-2692 | owner lamports += payout - fee |
| `move_treasury` | 2693-2710 | treasury lamports += fee, skipped when the fee is 0 |
| `settle_block` | 2460-2710 | every case: nothing due and memory untouched, or exactly those writes, or an error because a record is borrowed or a credit overflows |
| `settle_exits` | 2460 to exit | vault kept open: at most 341 instructions to the program's exit, no syscall, return value 0 with those writes or nonzero |
| `settled_conserves` | | the lamport total over any set of non-overlapping records containing the three is unchanged, even if some of the three are the same account |
| `settled_frame` | | every byte outside the three lamport fields is unchanged |
| `settle_effects` | | the final balances read back from VM memory, for three different accounts |
| `rec_of_input`, `apart_of_input` | | the account records Milestone 2 parses meet the record hypotheses above |
| `settle_start_exists` | | the hypotheses can be met: a keeper settling 3 SOL at 10 bps, fee 2,998,106 lamports |

`SettleStart` describes the registers and stack locals at pc 2460. In these theorems it is a hypothesis. Milestone 4 proves that the program reaches pc 2460 only in that state, and covers the vault-close wipe from pc 2711.

The example in `settle_start_exists` uses the rent minimum under the former rent parameters (1,893,120 lamports). With today's rent sysvar it is 700,400 (`minBalance_live`).

**Two statements from the plan needed restating.**
1. **"Wrong program id"** does not describe an attack on these programs.
   * The runtime always passes the id of the program that is executing, and neither binary compares that id against a constant.
   * The authority-relevant checks are owner checks, `is_owned_by(program_id)`, together with the PDA derivations. Those are what a later theorem should cover.
2. **"Missing the stored depositor's signer flag"** is not what ZAPPOS01 enforces, by design.
   * `SettleSolToOwner` requires the **caller** to sign.
   * The caller is either the stored owner, or one of the three configured keepers. A keeper can call only when the vault is not `owner_locked`.
   * Payouts always go to the stored owner and the treasury (`owner_dest == owner`, checked at source line 836).
   * So a theorem saying "a settle without the depositor's signature always fails" would be **false** for keeper-initiated settles.
   * The true statements are:
     * an unsigned caller is rejected. This is proved from the entrypoint.
     * a signed caller that is neither the owner nor a keeper, or any non-owner caller when the vault is locked, is rejected.
     * lamports can only go to the stored owner and the treasury.

## Theorems (Milestone 4): `SettleSolToOwner`, entrypoint to exit

`SettleEndToEnd.lean` states the result on the runtime's accounts. In full:

```lean
theorem zappos01_settle_sol_to_owner (f : FeatureSet) (invoke : Invoker) {cfg : SerializeCfg}
    {t : TxnCtx} {instr : InstrInfo} {M : Memory}
    (hM : EntryMemory cfg t instr M) (hro : Constants M) (lim : TxnLimits t instr)
    (htag : 0 < instr.data.size ∧ InstrInfo.tag instr = 4) :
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
              fun r => s'.mem.read? (prog f).memCfg (UInt64.ofNat (0x400000000 + (r + 72))) 8
```

It holds for every `FeatureSet`, account list (up to the runtime's 255), duplicate pattern and input layout, including the split-region layout mainnet uses. It says:

* **No CPI.** `Trace` describes every execution prefix, so this covers runs that fail. The only syscalls are `sol_memcmp_`, `sol_try_find_program_address`, `sol_get_rent_sysvar`, `sol_memset_` and `abort` (`allowedKeys`, named by `key_names`).
* **If the program returns 0, `Settlement` holds:**

| field | statement |
|---|---|
| `signed` | `accounts[0]`, the caller, signed |
| `configOwned`, `configPda`, `configData` | `accounts[1]` is owned by the program, is its `"cfg"` PDA, and holds a config |
| `vaultOwned`, `vaultData` | `accounts[2]` is owned by the program and holds a vault |
| `ownerStored` | the address of `accounts[3]` is the owner stored in the vault, `data[8..40]` |
| `treasuryStored` | the address of `accounts[4]` is the treasury stored in the config, `data[136..168]` |
| `authorized` | the caller is that owner, or a non-zero key in one of the config's three keeper slots while the vault's lock byte is not 1 |

* **And `Paid` holds**, with `rentMinimum` computed from the rent sysvar for 144 bytes, as the program does:
  * `basis = vault lamports - rentMinimum` (saturating at 0).
  * `fee = 0` if the caller is the owner, otherwise `basis * min fee_bps 200 / 10000`, rounded down.
  * `total` is the whole balance if the caller asked to close and the position is withdrawn or gone, otherwise `basis`. The fee is on `basis` either way.
  * When accounts 2, 3 and 4 are different accounts: the vault ends with `lamports - total`, the owner gains `total - fee`, and the treasury gains `fee`.
  * If the program took the position account for gone, `accounts[5]` is the vault's stored position, with 0 lamports and no data.
* **`SettleOk`** gives the exact final account memory (`Settled`): unchanged, the lamport writes of Milestone 3, or those writes plus the vault's data set to zero.

| theorem | pcs | statement |
|---|---|---|
| `serialized_full` | | every successful `serializeParameters`, in every layout, gives readable account data, duplicate markers that point backwards, and records holding the runtime's accounts |
| `run_entry` | 4002 to 583 | parsed input to the settle handler, or a nonzero exit |
| `settle_checks` | 584 to 2459 | every run exits nonzero, or reaches pc 2460 in `SettleStart` with all checks passed (`Checked`) |
| `leaf_spec` | 5010, 5074, 5120 | the compiler's soft-float routines compute the function `leaf` |
| `min_balance_spec` | 3644 | the rent minimum equals `minBalance`; `minBalance_live` and `minBalance_former` evaluate it to 700,400 and 1,893,120 lamports |
| `settle_runs` | 2460 to exit | every run exits nonzero, or returns 0 in `Settled`, for open and closed vaults |
| `close_wipes` | 2711 to exit | closing zeroes the vault's data, all of it, and nothing else |
| `settle_sol_to_owner` | 3920 to exit | the chain, over the input bytes |
| `Settled.balances` | | the final balances read back from VM memory |

**Successful runs exist.** The theorem is about runs that return 0. `scripts/SettleRun.lean` executes the pinned bytes in lean-svm on 18 settles in two layouts (mainnet and flat): 10 that must succeed, where it compares the balances with the definitions above, and 8 that must fail (stranger, no signature, keeper of a locked vault, other owner, other treasury twice, foreign vault, config that is not the PDA). This is execution, not proof. `check.sh` runs it.

**What the theorem does not say:**
* It does not promise success. A settle can still fail, for example when a credit overflows, an account is borrowed, or compute units run out.
* The final balances are in VM memory. What the runtime does after the exit (copying them back, and its own checks that lamports balance and that only writable accounts changed) is not covered.
* When the vault, owner destination or treasury are the same account, `Paid` gives no balances. `Settled` still gives the exact memory, and `settled_conserves` still applies.
* The PDA statement uses lean-svm's own SHA-256 and curve check.

## Limits

* These theorems are about lean-svm's model of the runtime. lean-svm is tested against Firedancer's conformance fixtures, but it is still a model.
* The SHA-256 link between `bin/*.so` and the Lean literal is checked outside Lean, by `gen.py --check` and `sha256sum`.
* The Milestone 1 block theorems assume the state at their start pc, as listed in each statement. The Milestone 2 theorems start at `Program.initState`.
* The Milestone 2 theorems assume the runtime's size limits (`Limits`): accounts of at most 10 MiB and instruction data of at most 1 MiB. They also assume enough compute units for the stated instruction bound.
* Milestone 4 assumes what `EntryMemory`, `TxnLimits` and `Constants` say: serialized input, a zeroed stack, the program's own read-only data, 64-bit lamport balances, and at most 256 accounts in the transaction.

## Remaining scope

Proved end to end for ZAPPOS01: rejection of unknown opcodes and unsigned callers (all 11 tags), and `SettleSolToOwner` (tag 4). Not proved:
* what a **signed** call of the other ten instructions does. For the instructions that make a CPI, that also needs a model of the programs they call (System, Meteora and others). The five CPI call sites are at pc 158, 212, 334, 2656 and 3343.
* ZAPPOL01 beyond its rejection paths.
* the runtime's work after the program exits.
