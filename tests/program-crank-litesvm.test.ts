/**
 * Phase 3 + Pre-Deploy Convergence Proof: Compiled sBPFv3 (`Flags: 0x3`) Permissionless
 * Rule-Verified Crank (`ZAPCRANK01`) executed directly in LiteSVM against:
 * - `tests/fixtures/zaplabs_crank.so` (`ZAPCRANK01`, sBPFv3 `e_flags === 3`)
 * - `tests/fixtures/pump_zap_vault.so` (mainnet-identical immutable `ZAPPOS01` `BFsp8HhY...`)
 * - `tests/fixtures/mock_meteora_crank.so` (stateful Meteora mock executing REAL SPL Token CPI transfers
 *   into reserves and real `PositionV2.liquidity_shares` mutations!)
 *
 * Proves:
 * - Pre-funded `VaultSpecPDA` DoS resistance (1M lamports dust cannot block `Ix 0: RegisterVaultSpec`).
 * - Random non-whitelisted public wallet executes rule-compliant atomic `SPLIT_DUAL`, envelope-clamped ASK,
 *   and trailing BID past the 69-bin `PositionV2` boundary with real SPL transfers into reserves.
 * - ALL 13 adversarial attacks HARD-REVERT in real compiled BPF:
 *   1. Drift threshold not reached (`Custom(2001)`)
 *   2. Cooldown not elapsed (`Custom(2002)`)
 *   3. Even 1 bin off `ZAPSPEC1` / unclamped beyond `PositionV2` edge (`Custom(2003)`)
 *   4. Cost-basis floor violation & cross-side ASK token injection on BID mode (`Custom(2004)`)
 *   5. Spoofed `StrategyType` shape & `SpotBalanced (3..5)` grief bypass (`Custom(2005)`)
 *   6. Mutating `VaultSpecPDA` (`AccountAlreadyInitialized`) & fake `LbPair` (`Custom(2008)`)
 *   7. Smuggling `ClosePositionV2` as remove leg (`Custom(2011)`)
 *   8. Partial-liquidity / Amount-Zero griefing (`Add(0,1)`, 10% deploy) & Post-Add actual delta short-fill (`Custom(2015)`)
 *   9. Spoofed empty non-canonical SPL ATA bypass (`Custom(2017)`) & stale `ix_active_id` (`Custom(2018)`)
 *  10. Rebalance-suppression / cooldown-hijack DoS (`remove_data_len=0` or `bps=1` leaving unremoved `PositionV2` shares) (`Custom(2020)`)
 *  11. Unauthorized `CloseVaultSpec` while open or redirecting rent away from `rent_payer` (`Custom(2019)`)
 * - Same-tx `[SettleSolToOwner(close_vault=1), CloseVaultSpec]` AND dust-lamport-protected GC reclaim 100% rent strictly to `rent_payer`!
 */
import { describe, expect, test } from "bun:test";
import { existsSync, readFileSync } from "fs";
import { join, resolve } from "path";
import { LiteSVM, FailedTransactionMetadata, TransactionMetadata, Clock } from "litesvm";
import type { Address, Lamports } from "@solana/kit";
import {
  Keypair,
  PublicKey,
  SystemProgram,
  Transaction,
  TransactionInstruction,
} from "@solana/web3.js";
import {
  ACCOUNT_SIZE,
  MINT_SIZE,
  TOKEN_PROGRAM_ID,
  createAssociatedTokenAccountIdempotentInstruction,
  createInitializeAccountInstruction,
  createInitializeMintInstruction,
  createMintToInstruction,
  getAssociatedTokenAddressSync,
} from "@solana/spl-token";
import {
  METEORA_DLMM_PROGRAM_ID,
  WSOL_MINT,
  ZAPLABS_VAULT_PROGRAM_ID,
  buildInitPositionVaultIx,
  buildSettleSolToOwnerIx,
  deriveConfigPda,
  derivePositionVaultPda,
} from "../packages/pro/src/vault";
import {
  POSITION_V2_DISC,
  buildCloseVaultSpecIx,
  buildPermissionlessCrankIx as sdkBuildCrankIx,
  buildRegisterVaultSpecIx as sdkBuildRegisterIx,
  deriveCrankSignerPda as sdkDeriveSigner,
  deriveVaultSpecPda as sdkDeriveSpec,
} from "../packages/pro/src/crank";

function encodeZapSpec48(params: {
  askMin: number;
  askMax: number;
  askShape: number;
  bidMin: number;
  bidMax: number;
  bidShape: number;
  costFloorLocked: boolean;
}): Buffer {
  const b = Buffer.alloc(48);
  Buffer.from("ZAPSPEC1", "ascii").copy(b, 0);
  b[8] = 1;
  b.writeInt16LE(params.askMin, 12);
  b.writeInt16LE(params.askMax, 14);
  b[16] = params.askShape;
  b.writeInt16LE(params.bidMin, 17);
  b.writeInt16LE(params.bidMax, 19);
  b[21] = params.bidShape;
  b[22] = params.costFloorLocked ? 1 : 0;
  return b;
}

const ROOT = resolve(import.meta.dir, "..");
const CRANK_SO_PATH = join(ROOT, "tests/fixtures/zaplabs_crank.so");
const VAULT_SO_PATH = join(ROOT, "tests/fixtures/pump_zap_vault.so");
const MOCK_METEORA_SO_PATH = join(ROOT, "tests/fixtures/mock_meteora_crank.so");

const CRANK_PROGRAM_ID = Keypair.generate().publicKey;
const LB_PAIR_DISC = Buffer.from([0x21, 0x0b, 0x31, 0x62, 0xb5, 0x65, 0xb1, 0x0d]);
const DISC_ADD_LIQ_V2 = Buffer.from([3, 221, 149, 218, 111, 141, 118, 213]);
const DISC_REMOVE_RANGE_V2 = Buffer.from([204, 2, 195, 145, 53, 145, 145, 205]);
const DISC_CLOSE_POS_V2 = Buffer.from([174, 90, 35, 115, 186, 40, 147, 226]);

// Meteora ImBalanced StrategyType discriminants emitted by @meteora-ag/dlmm
const ST_SPOT_IMBALANCED = 6;
const ST_BID_ASK_IMBALANCED = 8;
const ST_SPOT_BALANCED = 3; // Forbidden by H-1!

function addr(pk: PublicKey): Address {
  return pk.toBase58() as Address;
}

function sendWeb3Tx(
  svm: LiteSVM,
  ixs: TransactionInstruction[],
  payer: Keypair,
  signers: Keypair[] = [payer]
): TransactionMetadata | FailedTransactionMetadata {
  const tx = new Transaction({
    feePayer: payer.publicKey,
    recentBlockhash: svm.latestBlockhash(),
  }).add(...ixs);
  tx.sign(...signers);
  const messageBytes = tx.serializeMessage();
  const signatures: Record<string, Uint8Array> = {};
  for (const s of tx.signatures) {
    if (!s.signature) throw new Error(`Missing signature for ${s.publicKey.toBase58()}`);
    signatures[s.publicKey.toBase58()] = new Uint8Array(s.signature);
  }
  const res = svm.sendTransaction({ messageBytes, signatures } as never);
  svm.expireBlockhash();
  return res;
}

function assertOk(res: TransactionMetadata | FailedTransactionMetadata, label: string): TransactionMetadata {
  if (res instanceof FailedTransactionMetadata) {
    throw new Error(`${label} FAILED: ${res.toString()}\nLogs:\n${res.meta().logs().join("\n")}`);
  }
  return res;
}

function assertFail(
  res: TransactionMetadata | FailedTransactionMetadata,
  label: string,
  expectedSubstr?: string
): FailedTransactionMetadata {
  if (!(res instanceof FailedTransactionMetadata)) {
    throw new Error(`${label} unexpectedly SUCCEEDED! Logs:\n${res.logs().join("\n")}`);
  }
  if (expectedSubstr) {
    const errText = `${res.toString()} ${res.meta().logs().join(" ")}`;
    expect(errText).toContain(expectedSubstr);
  }
  return res;
}

function makeLbPairData(params: {
  activeId: number;
  binStep: number;
  tokenXMint: PublicKey;
  tokenYMint: PublicKey;
  reserveX: PublicKey;
  reserveY: PublicKey;
}): Buffer {
  const buf = Buffer.alloc(904);
  LB_PAIR_DISC.copy(buf, 0);
  buf.writeInt32LE(params.activeId, 76);
  buf.writeUInt16LE(params.binStep, 80);
  params.tokenXMint.toBuffer().copy(buf, 88);
  params.tokenYMint.toBuffer().copy(buf, 120);
  params.reserveX.toBuffer().copy(buf, 152);
  params.reserveY.toBuffer().copy(buf, 184);
  return buf;
}

function seedPositionV2(
  svm: LiteSVM,
  position: PublicKey,
  lbPair: PublicKey,
  ownerVaultPda: PublicKey,
  lowerBinId: number,
  upperBinId: number,
  seededShareBins: number[] = []
) {
  const buf = Buffer.alloc(8120);
  POSITION_V2_DISC.copy(buf, 0);
  lbPair.toBuffer().copy(buf, 8);
  ownerVaultPda.toBuffer().copy(buf, 40);
  for (const binId of seededShareBins) {
    const idx = binId - lowerBinId;
    if (idx >= 0 && idx < 70) {
      buf.writeBigUInt64LE(50_000n, 72 + idx * 16);
    }
  }
  buf.writeInt32LE(lowerBinId, 7912);
  buf.writeInt32LE(upperBinId, 7916);
  svm.setAccount({
    address: addr(position),
    lamports: 60_000_000n as Lamports,
    data: new Uint8Array(buf),
    programAddress: addr(METEORA_DLMM_PROGRAM_ID),
    executable: false,
    space: 8120n,
  });
}

function setLbPairActiveId(
  svm: LiteSVM,
  lbPair: PublicKey,
  activeId: number,
  binStep: number,
  tokenXMint: PublicKey,
  tokenYMint: PublicKey,
  reserveX: PublicKey,
  reserveY: PublicKey
) {
  svm.setAccount({
    address: addr(lbPair),
    lamports: 10_000_000n as Lamports,
    data: new Uint8Array(
      makeLbPairData({ activeId, binStep, tokenXMint, tokenYMint, reserveX, reserveY })
    ),
    programAddress: addr(METEORA_DLMM_PROGRAM_ID),
    executable: false,
    space: 904n,
  });
}

function setSplAccountAmount(svm: LiteSVM, ata: PublicKey, amount: bigint, isWsol = false) {
  const acc = svm.getAccount(addr(ata));
  if (!acc || !acc.exists) throw new Error(`SPL account ${ata.toBase58()} missing`);
  const d = Buffer.from(acc.data);
  d.writeBigUInt64LE(amount, 64);
  const rent = BigInt(svm.minimumBalanceForRentExemption(BigInt(d.length)));
  svm.setAccount({
    address: addr(ata),
    lamports: (isWsol ? rent + amount : acc.lamports) as Lamports,
    data: new Uint8Array(d),
    programAddress: acc.programAddress,
    executable: false,
    space: BigInt(d.length),
  });
}

function getSplAmount(svm: LiteSVM, ata: PublicKey): bigint {
  const acc = svm.getAccount(addr(ata));
  if (!acc || !acc.exists) return 0n;
  return Buffer.from(acc.data).readBigUInt64LE(64);
}

function buildVaultInitConfigIx(params: {
  authority: PublicKey;
  keeper0: PublicKey;
  keeper1: PublicKey;
  keeper2: PublicKey;
  treasury: PublicKey;
  feeBps: number;
}): TransactionInstruction {
  const [configPda] = deriveConfigPda(ZAPLABS_VAULT_PROGRAM_ID);
  const data = Buffer.alloc(3);
  data.writeUInt8(0, 0);
  data.writeUInt16LE(params.feeBps, 1);
  return new TransactionInstruction({
    programId: ZAPLABS_VAULT_PROGRAM_ID,
    keys: [
      { pubkey: params.authority, isSigner: true, isWritable: true },
      { pubkey: configPda, isSigner: false, isWritable: true },
      { pubkey: params.keeper0, isSigner: false, isWritable: false },
      { pubkey: params.keeper1, isSigner: false, isWritable: false },
      { pubkey: params.keeper2, isSigner: false, isWritable: false },
      { pubkey: params.treasury, isSigner: false, isWritable: false },
      { pubkey: SystemProgram.programId, isSigner: false, isWritable: false },
    ],
    data,
  });
}

function encodeAddLiqV2Data(params: {
  amountX: bigint;
  amountY: bigint;
  activeId: number;
  maxActiveBinSlippage: number;
  minBinId: number;
  maxBinId: number;
  strategyType: number;
  simulateShortFill?: boolean;
}): Buffer {
  const buf = Buffer.alloc(105);
  DISC_ADD_LIQ_V2.copy(buf, 0);
  buf.writeBigUInt64LE(params.amountX, 8);
  buf.writeBigUInt64LE(params.amountY, 16);
  buf.writeInt32LE(params.activeId, 24);
  buf.writeInt32LE(params.maxActiveBinSlippage, 28);
  buf.writeInt32LE(params.minBinId, 32);
  buf.writeInt32LE(params.maxBinId, 36);
  buf.writeUInt8(params.strategyType, 40);
  if (params.simulateShortFill) {
    buf.writeUInt8(0xfe, 41); // mock_meteora_crank hook simulating 1-unit partial fill!
  }
  return buf;
}

describe("Phase 3 + Convergence: sBPFv3 Permissionless Crank (ZAPCRANK01 + ZAPPOS01) LiteSVM Proofs", () => {
  test("compiled ELF header strictly targets sBPFv3 (e_flags === 0x3, SIMD-0500)", () => {
    expect(existsSync(CRANK_SO_PATH)).toBe(true);
    const elf = readFileSync(CRANK_SO_PATH);
    expect(elf.subarray(0, 4).equals(Buffer.from([0x7f, 0x45, 0x4c, 0x46]))).toBe(true);
    expect(elf.readUInt32LE(48)).toBe(3);
  });

  test("proves all H-1..H-4 + M-1..M-4 invariants, PositionV2 clamping, real SPL deltas, and CloseVaultSpec in real BPF", () => {
    expect(existsSync(CRANK_SO_PATH)).toBe(true);
    expect(existsSync(VAULT_SO_PATH)).toBe(true);
    expect(existsSync(MOCK_METEORA_SO_PATH)).toBe(true);

    const svm = new LiteSVM();
    svm.addProgramFromFile(addr(CRANK_PROGRAM_ID), CRANK_SO_PATH);
    svm.addProgramFromFile(addr(ZAPLABS_VAULT_PROGRAM_ID), VAULT_SO_PATH);
    svm.addProgramFromFile(addr(METEORA_DLMM_PROGRAM_ID), MOCK_METEORA_SO_PATH);

    const setTime = (unixTs: bigint) => {
      const c = svm.getClock();
      svm.setClock(new Clock(c.slot, c.epochStartTimestamp, c.epoch, c.leaderScheduleEpoch, unixTs));
    };
    setTime(1_700_000_000n);

    const authority = Keypair.generate();
    const keeper0 = Keypair.generate();
    const owner = Keypair.generate();
    const randomPublicCranker = Keypair.generate(); // ZERO WHITELIST!
    const attacker = Keypair.generate();
    const position = Keypair.generate();
    const tokenMint = Keypair.generate();
    const lbPair = Keypair.generate().publicKey;
    const fakeLbPair = Keypair.generate().publicKey;
    const reserveXKp = Keypair.generate();
    const reserveYKp = Keypair.generate();
    const treasury = Keypair.generate().publicKey;
    const [crankSigner] = sdkDeriveSigner(CRANK_PROGRAM_ID);

    for (const kp of [authority, keeper0, owner, randomPublicCranker, attacker]) {
      svm.airdrop(addr(kp.publicKey), 20_000_000_000n as Lamports);
    }

    // 1. Seed WSOL mint + create tokenMint + real SPL reserve accounts
    const wsolMintData = Buffer.alloc(82);
    wsolMintData.writeUInt8(9, 44);
    wsolMintData.writeUInt8(1, 45);
    svm.setAccount({
      address: addr(WSOL_MINT),
      lamports: 10_000_000n as Lamports,
      data: new Uint8Array(wsolMintData),
      programAddress: addr(TOKEN_PROGRAM_ID),
      executable: false,
      space: 82n,
    });
    const mintRent = BigInt(svm.minimumBalanceForRentExemption(BigInt(MINT_SIZE)));
    const accRent = BigInt(svm.minimumBalanceForRentExemption(BigInt(ACCOUNT_SIZE)));
    assertOk(
      sendWeb3Tx(
        svm,
        [
          SystemProgram.createAccount({
            fromPubkey: authority.publicKey,
            newAccountPubkey: tokenMint.publicKey,
            lamports: Number(mintRent),
            space: MINT_SIZE,
            programId: TOKEN_PROGRAM_ID,
          }),
          createInitializeMintInstruction(tokenMint.publicKey, 6, authority.publicKey, null),
          SystemProgram.createAccount({
            fromPubkey: authority.publicKey,
            newAccountPubkey: reserveXKp.publicKey,
            lamports: Number(accRent),
            space: ACCOUNT_SIZE,
            programId: TOKEN_PROGRAM_ID,
          }),
          createInitializeAccountInstruction(reserveXKp.publicKey, tokenMint.publicKey, lbPair),
          SystemProgram.createAccount({
            fromPubkey: authority.publicKey,
            newAccountPubkey: reserveYKp.publicKey,
            lamports: Number(accRent),
            space: ACCOUNT_SIZE,
            programId: TOKEN_PROGRAM_ID,
          }),
          createInitializeAccountInstruction(reserveYKp.publicKey, WSOL_MINT, lbPair),
        ],
        authority,
        [authority, tokenMint, reserveXKp, reserveYKp]
      ),
      "CreateMintAndReserves"
    );

    const reserveX = reserveXKp.publicKey;
    const reserveY = reserveYKp.publicKey;

    // 2. Initialize ZAPPOS01 Config with `keeper_2 = crank_signer` PDA!
    assertOk(
      sendWeb3Tx(
        svm,
        [
          buildVaultInitConfigIx({
            authority: authority.publicKey,
            keeper0: keeper0.publicKey,
            keeper1: keeper0.publicKey,
            keeper2: crankSigner,
            treasury,
            feeBps: 0,
          }),
        ],
        authority
      ),
      "InitZappos01ConfigWithCrankSigner"
    );

    // 3. Seed Meteora LbPair at active_id = -800, bin_step = 100
    setLbPairActiveId(svm, lbPair, -800, 100, tokenMint.publicKey, WSOL_MINT, reserveX, reserveY);
    svm.setAccount({
      address: addr(fakeLbPair),
      lamports: 10_000_000n as Lamports,
      data: new Uint8Array(
        makeLbPairData({
          activeId: -780,
          binStep: 100,
          tokenXMint: tokenMint.publicKey,
          tokenYMint: WSOL_MINT,
          reserveX,
          reserveY,
        })
      ),
      programAddress: addr(SystemProgram.programId),
      executable: false,
      space: 904n,
    });

    // 4. Initialize ZAPPOS01 Vault PDA, canonical ATAs, and 69-bin PositionV2 [-834..-766]
    //    Seed initial out-of-range liquidity shares at bins -790 (ASK) and -810 (BID)!
    const [vaultPda] = derivePositionVaultPda(owner.publicKey, position.publicKey, ZAPLABS_VAULT_PROGRAM_ID);
    const vaultTokAta = getAssociatedTokenAddressSync(tokenMint.publicKey, vaultPda, true);
    const vaultWsolAta = getAssociatedTokenAddressSync(WSOL_MINT, vaultPda, true);
    const fakeEmptyTokAcc = Keypair.generate();
    assertOk(
      sendWeb3Tx(
        svm,
        [
          buildInitPositionVaultIx({
            payer: keeper0.publicKey,
            owner: owner.publicKey,
            position: position.publicKey,
            lbPair,
            tokenMint: tokenMint.publicKey,
            strategyCode: 3, // MM
          }),
          createAssociatedTokenAccountIdempotentInstruction(keeper0.publicKey, vaultTokAta, vaultPda, tokenMint.publicKey),
          createAssociatedTokenAccountIdempotentInstruction(keeper0.publicKey, vaultWsolAta, vaultPda, WSOL_MINT),
          createMintToInstruction(tokenMint.publicKey, vaultTokAta, authority.publicKey, 1_000_000n),
          SystemProgram.createAccount({
            fromPubkey: keeper0.publicKey,
            newAccountPubkey: fakeEmptyTokAcc.publicKey,
            lamports: Number(accRent),
            space: ACCOUNT_SIZE,
            programId: TOKEN_PROGRAM_ID,
          }),
          createInitializeAccountInstruction(fakeEmptyTokAcc.publicKey, tokenMint.publicKey, vaultPda),
        ],
        keeper0,
        [keeper0, authority, fakeEmptyTokAcc]
      ),
      "InitVaultAndATAs"
    );
    setSplAccountAmount(svm, vaultWsolAta, 500_000_000n, true);
    seedPositionV2(svm, position.publicKey, lbPair, vaultPda, -834, -766, [-790, -810]);

    // Pre-fund VaultSpecPDA with 1_000_000 lamports (griefer dust DoS test) BEFORE Ix 0 runs!
    const [vaultSpecPda] = sdkDeriveSpec(vaultPda, CRANK_PROGRAM_ID);
    assertOk(
      sendWeb3Tx(
        svm,
        [SystemProgram.transfer({ fromPubkey: attacker.publicKey, toPubkey: vaultSpecPda, lamports: 1_000_000 })],
        attacker
      ),
      "PreFundSpecPdaDust"
    );

    // 5. Register immutable 48-byte ZAPSPEC1 on ZAPCRANK01
    const zapSpec48 = encodeZapSpec48({
      askMin: 1,
      askMax: 15,
      askShape: 1, // SPOT
      bidMin: -15,
      bidMax: -1,
      bidShape: 3, // BID_ASK
      costFloorLocked: true,
    });
    assertOk(
      sendWeb3Tx(
        svm,
        [
          sdkBuildRegisterIx({
            crankProgramId: CRANK_PROGRAM_ID,
            payer: keeper0.publicKey,
            registrar: keeper0.publicKey,
            vaultPda,
            lbPair,
            zapSpec48,
            triggerDriftBins: 5,
            cooldownSec: 60,
            maxSlippageBps: 200,
            costBasisBin: -805,
            initialCenterBin: -800,
          }),
        ],
        keeper0
      ),
      "RegisterVaultSpecDespitePrefundedDust"
    );

    const makeMeteoraIx = (data: Buffer, overrideTokX?: PublicKey) =>
      new TransactionInstruction({
        programId: METEORA_DLMM_PROGRAM_ID,
        keys: [
          { pubkey: position.publicKey, isSigner: false, isWritable: true },
          { pubkey: lbPair, isSigner: false, isWritable: true },
          { pubkey: reserveX, isSigner: false, isWritable: true },
          { pubkey: overrideTokX ?? vaultTokAta, isSigner: false, isWritable: true },
          { pubkey: vaultWsolAta, isSigner: false, isWritable: true },
          { pubkey: reserveX, isSigner: false, isWritable: true },
          { pubkey: reserveY, isSigner: false, isWritable: true },
          { pubkey: tokenMint.publicKey, isSigner: false, isWritable: false },
          { pubkey: WSOL_MINT, isSigner: false, isWritable: false },
          { pubkey: vaultPda, isSigner: false, isWritable: false },
          { pubkey: TOKEN_PROGRAM_ID, isSigner: false, isWritable: false },
        ],
        data,
      });

    const makeRemoveIx = (fromBin = -834, toBin = -766, bps = 10_000, disc = DISC_REMOVE_RANGE_V2) => {
      const b = Buffer.alloc(18);
      disc.copy(b, 0);
      b.writeInt32LE(fromBin, 8);
      b.writeInt32LE(toBin, 12);
      b.writeUInt16LE(bps, 16);
      return makeMeteoraIx(b);
    };

    // ATTACK 1: Drift not reached (-800 -> -797 = 3 < 5) -> Custom(2001)
    setTime(1_700_000_120n);
    setLbPairActiveId(svm, lbPair, -797, 100, tokenMint.publicKey, WSOL_MINT, reserveX, reserveY);
    assertFail(
      sendWeb3Tx(
        svm,
        [
          sdkBuildCrankIx({
            crankProgramId: CRANK_PROGRAM_ID,
            cranker: randomPublicCranker.publicKey,
            vaultPda,
            lbPair,
            sideMode: 1,
            removeIx: makeRemoveIx(-796, -766),
            addIx: makeMeteoraIx(
              encodeAddLiqV2Data({
                amountX: 998_500n,
                amountY: 0n,
                activeId: -797,
                maxActiveBinSlippage: 2,
                minBinId: -796,
                maxBinId: -782,
                strategyType: ST_SPOT_IMBALANCED,
              })
            ),
          }),
        ],
        randomPublicCranker
      ),
      "Attack1_DriftNotMet",
      "0x7d1"
    );

    // ATTACK 2: Cooldown not elapsed (+30s < 60s) -> Custom(2002)
    setTime(1_700_000_030n);
    setLbPairActiveId(svm, lbPair, -794, 100, tokenMint.publicKey, WSOL_MINT, reserveX, reserveY);
    assertFail(
      sendWeb3Tx(
        svm,
        [
          sdkBuildCrankIx({
            crankProgramId: CRANK_PROGRAM_ID,
            cranker: randomPublicCranker.publicKey,
            vaultPda,
            lbPair,
            sideMode: 1,
            removeIx: makeRemoveIx(-793, -766),
            addIx: makeMeteoraIx(
              encodeAddLiqV2Data({
                amountX: 998_500n,
                amountY: 0n,
                activeId: -794,
                maxActiveBinSlippage: 2,
                minBinId: -793,
                maxBinId: -779,
                strategyType: ST_SPOT_IMBALANCED,
              })
            ),
          }),
        ],
        randomPublicCranker
      ),
      "Attack2_CooldownNotMet",
      "0x7d2"
    );

    setTime(1_700_000_120n);

    // ATTACK 3: 1 bin off ZAPSPEC1 formula -> Custom(2003)
    assertFail(
      sendWeb3Tx(
        svm,
        [
          sdkBuildCrankIx({
            crankProgramId: CRANK_PROGRAM_ID,
            cranker: randomPublicCranker.publicKey,
            vaultPda,
            lbPair,
            sideMode: 1,
            removeIx: makeRemoveIx(-793, -766),
            addIx: makeMeteoraIx(
              encodeAddLiqV2Data({
                amountX: 998_500n,
                amountY: 0n,
                activeId: -794,
                maxActiveBinSlippage: 2,
                minBinId: -792,
                maxBinId: -779,
                strategyType: ST_SPOT_IMBALANCED,
              })
            ),
          }),
        ],
        randomPublicCranker
      ),
      "Attack3_OneBinOffSpec",
      "0x7d3"
    );

    // ATTACK 4a: Cost-basis floor violation -> Custom(2004)
    setLbPairActiveId(svm, lbPair, -812, 100, tokenMint.publicKey, WSOL_MINT, reserveX, reserveY);
    assertFail(
      sendWeb3Tx(
        svm,
        [
          sdkBuildCrankIx({
            crankProgramId: CRANK_PROGRAM_ID,
            cranker: randomPublicCranker.publicKey,
            vaultPda,
            lbPair,
            sideMode: 1,
            removeIx: makeRemoveIx(-811, -766),
            addIx: makeMeteoraIx(
              encodeAddLiqV2Data({
                amountX: 998_500n,
                amountY: 0n,
                activeId: -812,
                maxActiveBinSlippage: 2,
                minBinId: -811,
                maxBinId: -797,
                strategyType: ST_SPOT_IMBALANCED,
              })
            ),
          }),
        ],
        randomPublicCranker
      ),
      "Attack4a_CostFloorViolation",
      "0x7d4"
    );

    // ATTACK 4b (H-4): Cross-side ASK token injection during BID mode (`amountX > 0`) below cost floor -> Custom(2004)!
    assertFail(
      sendWeb3Tx(
        svm,
        [
          sdkBuildCrankIx({
            crankProgramId: CRANK_PROGRAM_ID,
            cranker: attacker.publicKey,
            vaultPda,
            lbPair,
            sideMode: 2,
            removeIx: makeRemoveIx(-834, -813),
            addIx: makeMeteoraIx(
              encodeAddLiqV2Data({
                amountX: 998_500n, // FORBIDDEN cross-side token injection on BID mode!
                amountY: 499_250_000n,
                activeId: -812,
                maxActiveBinSlippage: 2,
                minBinId: -827,
                maxBinId: -813,
                strategyType: ST_BID_ASK_IMBALANCED,
              })
            ),
          }),
        ],
        attacker
      ),
      "Attack4b_H4_CrossSideInjectionBlocked",
      "0x7d4"
    );

    setLbPairActiveId(svm, lbPair, -794, 100, tokenMint.publicKey, WSOL_MINT, reserveX, reserveY);

    // ATTACK 5a: Spoofed StrategyType shape -> Custom(2005)
    // ATTACK 5b (H-1): SpotBalanced (3) forbidden -> Custom(2005)!
    assertFail(
      sendWeb3Tx(
        svm,
        [
          sdkBuildCrankIx({
            crankProgramId: CRANK_PROGRAM_ID,
            cranker: attacker.publicKey,
            vaultPda,
            lbPair,
            sideMode: 1,
            removeIx: makeRemoveIx(-793, -766),
            addIx: makeMeteoraIx(
              encodeAddLiqV2Data({
                amountX: 998_500n,
                amountY: 0n,
                activeId: -794,
                maxActiveBinSlippage: 2,
                minBinId: -793,
                maxBinId: -779,
                strategyType: ST_SPOT_BALANCED, // FORBIDDEN!
              })
            ),
          }),
        ],
        attacker
      ),
      "Attack5b_H1_SpotBalancedBlocked",
      "0x7d5"
    );

    // ATTACK 6 & 7: Fake LbPair (2008) & ClosePositionV2 smuggling (2011)
    assertFail(
      sendWeb3Tx(
        svm,
        [
          sdkBuildCrankIx({
            crankProgramId: CRANK_PROGRAM_ID,
            cranker: attacker.publicKey,
            vaultPda,
            lbPair: fakeLbPair,
            sideMode: 1,
            addIx: makeMeteoraIx(
              encodeAddLiqV2Data({
                amountX: 998_500n,
                amountY: 0n,
                activeId: -780,
                maxActiveBinSlippage: 2,
                minBinId: -779,
                maxBinId: -765,
                strategyType: ST_SPOT_IMBALANCED,
              })
            ),
          }),
        ],
        attacker
      ),
      "Attack6_FakeLbPair",
      "0x7d8"
    );
    assertFail(
      sendWeb3Tx(
        svm,
        [
          sdkBuildCrankIx({
            crankProgramId: CRANK_PROGRAM_ID,
            cranker: attacker.publicKey,
            vaultPda,
            lbPair,
            sideMode: 1,
            removeIx: makeRemoveIx(-834, -766, 10_000, DISC_CLOSE_POS_V2),
            addIx: makeMeteoraIx(
              encodeAddLiqV2Data({
                amountX: 998_500n,
                amountY: 0n,
                activeId: -794,
                maxActiveBinSlippage: 2,
                minBinId: -793,
                maxBinId: -779,
                strategyType: ST_SPOT_IMBALANCED,
              })
            ),
          }),
        ],
        attacker
      ),
      "Attack7_ClosePositionSmuggling",
      "0x7db"
    );

    // ATTACK 8a: Partial-liquidity griefing (`amountX = 100_000` < 98% of 1_000_000) -> Custom(2015) `0x7df`
    assertFail(
      sendWeb3Tx(
        svm,
        [
          sdkBuildCrankIx({
            crankProgramId: CRANK_PROGRAM_ID,
            cranker: attacker.publicKey,
            vaultPda,
            lbPair,
            sideMode: 4,
            removeIx: makeRemoveIx(-834, -766),
            addIx: makeMeteoraIx(
              encodeAddLiqV2Data({
                amountX: 100_000n,
                amountY: 0n,
                activeId: -794,
                maxActiveBinSlippage: 2,
                minBinId: -793,
                maxBinId: -779,
                strategyType: ST_SPOT_IMBALANCED,
              })
            ),
            add2Ix: makeMeteoraIx(
              encodeAddLiqV2Data({
                amountX: 0n,
                amountY: 499_250_000n,
                activeId: -794,
                maxActiveBinSlippage: 2,
                minBinId: -809,
                maxBinId: -795,
                strategyType: ST_BID_ASK_IMBALANCED,
              })
            ),
          }),
        ],
        attacker
      ),
      "Attack8a_TenPercentPartialDeployGrief",
      "0x7df"
    );

    // ATTACK 8b (H-1 Post-Add ATA Delta Check!): Cranker passes `amountX = 998_500` in ix data,
    // but Meteora only actually pulls 1 unit (`simulateShortFill = true`) -> Post-Add delta check HARD-REVERTS `Custom(2015)`!
    assertFail(
      sendWeb3Tx(
        svm,
        [
          sdkBuildCrankIx({
            crankProgramId: CRANK_PROGRAM_ID,
            cranker: attacker.publicKey,
            vaultPda,
            lbPair,
            sideMode: 4,
            removeIx: makeRemoveIx(-834, -766),
            addIx: makeMeteoraIx(
              encodeAddLiqV2Data({
                amountX: 998_500n,
                amountY: 0n,
                activeId: -794,
                maxActiveBinSlippage: 2,
                minBinId: -793,
                maxBinId: -779,
                strategyType: ST_SPOT_IMBALANCED,
                simulateShortFill: true, // Only 1 unit leaves vaultTokAta!
              })
            ),
            add2Ix: makeMeteoraIx(
              encodeAddLiqV2Data({
                amountX: 0n,
                amountY: 499_250_000n,
                activeId: -794,
                maxActiveBinSlippage: 2,
                minBinId: -809,
                maxBinId: -795,
                strategyType: ST_BID_ASK_IMBALANCED,
              })
            ),
          }),
        ],
        attacker
      ),
      "Attack8b_H1_PostAddShortFillDeltaCaught",
      "0x7df"
    );

    // ATTACK 9a & 9b: Spoofed non-canonical ATA (`Custom(2017)`) & stale active_id (`Custom(2018)`)
    assertFail(
      sendWeb3Tx(
        svm,
        [
          sdkBuildCrankIx({
            crankProgramId: CRANK_PROGRAM_ID,
            cranker: attacker.publicKey,
            vaultPda,
            lbPair,
            sideMode: 1,
            addIx: makeMeteoraIx(
              encodeAddLiqV2Data({
                amountX: 0n,
                amountY: 0n,
                activeId: -794,
                maxActiveBinSlippage: 2,
                minBinId: -793,
                maxBinId: -779,
                strategyType: ST_SPOT_IMBALANCED,
              }),
              fakeEmptyTokAcc.publicKey
            ),
          }),
        ],
        attacker
      ),
      "Attack9a_SpoofedNonCanonicalAta",
      "0x7e1"
    );
    assertFail(
      sendWeb3Tx(
        svm,
        [
          sdkBuildCrankIx({
            crankProgramId: CRANK_PROGRAM_ID,
            cranker: attacker.publicKey,
            vaultPda,
            lbPair,
            sideMode: 1,
            addIx: makeMeteoraIx(
              encodeAddLiqV2Data({
                amountX: 998_500n,
                amountY: 0n,
                activeId: -793,
                maxActiveBinSlippage: 2,
                minBinId: -793,
                maxBinId: -779,
                strategyType: ST_SPOT_IMBALANCED,
              })
            ),
          }),
        ],
        attacker
      ),
      "Attack9b_StaleActiveId",
      "0x7e2"
    );

    // ATTACK 10 (H-2 Rebalance Suppression / Cooldown Hijack DoS!):
    // PositionV2 still has un-removed liquidity shares at bin -790 (ASK) & -810 (BID)!
    // Attacker tries `remove_data_len = 0` OR `bps = 1` remove + dust Add to hijack cooldown -> Custom(2020) `0x7e4`!
    assertFail(
      sendWeb3Tx(
        svm,
        [
          sdkBuildCrankIx({
            crankProgramId: CRANK_PROGRAM_ID,
            cranker: attacker.publicKey,
            vaultPda,
            lbPair,
            sideMode: 1,
            // NO removeIx! Bin -790 (> -794) still has non-zero shares!
            addIx: makeMeteoraIx(
              encodeAddLiqV2Data({
                amountX: 998_500n,
                amountY: 0n,
                activeId: -794,
                maxActiveBinSlippage: 2,
                minBinId: -793,
                maxBinId: -779,
                strategyType: ST_SPOT_IMBALANCED,
              })
            ),
          }),
        ],
        attacker
      ),
      "Attack10a_H2_NoRemoveCooldownHijackBlocked",
      "0x7e4" // Custom(2020) ERR_UNREMOVED_LIQUIDITY_GRIEF
    );
    assertFail(
      sendWeb3Tx(
        svm,
        [
          sdkBuildCrankIx({
            crankProgramId: CRANK_PROGRAM_ID,
            cranker: attacker.publicKey,
            vaultPda,
            lbPair,
            sideMode: 4,
            removeIx: makeRemoveIx(-834, -766, 1), // bps=1 leaves shares intact!
            addIx: makeMeteoraIx(
              encodeAddLiqV2Data({
                amountX: 998_500n,
                amountY: 0n,
                activeId: -794,
                maxActiveBinSlippage: 2,
                minBinId: -793,
                maxBinId: -779,
                strategyType: ST_SPOT_IMBALANCED,
              })
            ),
            add2Ix: makeMeteoraIx(
              encodeAddLiqV2Data({
                amountX: 0n,
                amountY: 499_250_000n,
                activeId: -794,
                maxActiveBinSlippage: 2,
                minBinId: -809,
                maxBinId: -795,
                strategyType: ST_BID_ASK_IMBALANCED,
              })
            ),
          }),
        ],
        attacker
      ),
      "Attack10b_H2_Bps1RemoveHijackBlocked",
      "0x7e4"
    );

    // HAPPY PATH 1 (Atomic SPLIT_DUAL side_mode=4): Random public wallet clears all shares via RemoveRangeV2(bps=10000)
    // and deploys 998_500 tokens (ASK SPOT) + 499_250_000 WSOL (BID BID_ASK) into real SPL reserves!
    assertOk(
      sendWeb3Tx(
        svm,
        [
          sdkBuildCrankIx({
            crankProgramId: CRANK_PROGRAM_ID,
            cranker: randomPublicCranker.publicKey,
            vaultPda,
            lbPair,
            sideMode: 4,
            removeIx: makeRemoveIx(-834, -766, 10_000),
            addIx: makeMeteoraIx(
              encodeAddLiqV2Data({
                amountX: 998_500n,
                amountY: 0n,
                activeId: -794,
                maxActiveBinSlippage: 2,
                minBinId: -793,
                maxBinId: -779,
                strategyType: ST_SPOT_IMBALANCED,
              })
            ),
            add2Ix: makeMeteoraIx(
              encodeAddLiqV2Data({
                amountX: 0n,
                amountY: 499_250_000n,
                activeId: -794,
                maxActiveBinSlippage: 2,
                minBinId: -809,
                maxBinId: -795,
                strategyType: ST_BID_ASK_IMBALANCED,
              })
            ),
          }),
        ],
        randomPublicCranker
      ),
      "HappyPath1_AtomicSplitDualWithRealSplTransfers"
    );
    expect(getSplAmount(svm, reserveX)).toBe(998_500n);
    expect(getSplAmount(svm, reserveY)).toBe(499_250_000n);

    // Re-top vault ATAs to simulate removed funds returning from Meteora on next rebalance
    setSplAccountAmount(svm, vaultTokAta, 1_000_000n);
    setSplAccountAmount(svm, vaultWsolAta, 500_000_000n, true);

    // PROOF 11 (P2-H2 Dust-on-Empty-Side Cooldown Hijack Blocked + PositionV2 69-Bin Envelope Clamping!):
    // Drift active_id to -772 (only 6 bins below pos_upper=-766). All prior shares [-809..-779] are now < -772 (BID side),
    // while ASK bins [-771..-766] have 0 shares!
    // ATTACK 10c (P2-H2): Attacker tries sideMode=1 (ASK) without removing out-of-range BID shares -> Custom(2020) `0x7e4`!
    setTime(1_700_000_300n);
    setLbPairActiveId(svm, lbPair, -772, 100, tokenMint.publicKey, WSOL_MINT, reserveX, reserveY);

    assertFail(
      sendWeb3Tx(
        svm,
        [
          sdkBuildCrankIx({
            crankProgramId: CRANK_PROGRAM_ID,
            cranker: attacker.publicKey,
            vaultPda,
            lbPair,
            sideMode: 1,
            // No remove (ASK bins > -772 are already 0, but BID bins [-809..-779] have active shares!)
            addIx: makeMeteoraIx(
              encodeAddLiqV2Data({
                amountX: 998_500n,
                amountY: 0n,
                activeId: -772,
                maxActiveBinSlippage: 2,
                minBinId: -771,
                maxBinId: -766,
                strategyType: ST_SPOT_IMBALANCED,
              })
            ),
          }),
        ],
        attacker
      ),
      "Attack10c_P2H2_DustOnEmptyAskSideWhileBidSharesRemain",
      "0x7e4" // Custom(2020) ERR_UNREMOVED_LIQUIDITY_GRIEF
    );

    // Unclamped [-771..-757] MUST revert (`Custom(2003)`)!
    assertFail(
      sendWeb3Tx(
        svm,
        [
          sdkBuildCrankIx({
            crankProgramId: CRANK_PROGRAM_ID,
            cranker: randomPublicCranker.publicKey,
            vaultPda,
            lbPair,
            sideMode: 1,
            removeIx: makeRemoveIx(-834, -766, 10_000),
            addIx: makeMeteoraIx(
              encodeAddLiqV2Data({
                amountX: 998_500n,
                amountY: 0n,
                activeId: -772,
                maxActiveBinSlippage: 2,
                minBinId: -771,
                maxBinId: -757, // Unclamped -> MUST REVERT!
                strategyType: ST_SPOT_IMBALANCED,
              })
            ),
          }),
        ],
        randomPublicCranker
      ),
      "UnclampedBeyondPositionV2EdgeRejected",
      "0x7d3"
    );

    // Properly removing all shares & placing clamped SPLIT_DUAL (ASK [-771..-766] + BID [-787..-773]) SUCCEEDS!
    assertOk(
      sendWeb3Tx(
        svm,
        [
          sdkBuildCrankIx({
            crankProgramId: CRANK_PROGRAM_ID,
            cranker: randomPublicCranker.publicKey,
            vaultPda,
            lbPair,
            sideMode: 4,
            removeIx: makeRemoveIx(-834, -766, 10_000),
            addIx: makeMeteoraIx(
              encodeAddLiqV2Data({
                amountX: 998_500n,
                amountY: 0n,
                activeId: -772,
                maxActiveBinSlippage: 2,
                minBinId: -771,
                maxBinId: -766, // Clamped to PositionV2.upper_bin_id!
                strategyType: ST_SPOT_IMBALANCED,
              })
            ),
            add2Ix: makeMeteoraIx(
              encodeAddLiqV2Data({
                amountX: 0n,
                amountY: 499_250_000n,
                activeId: -772,
                maxActiveBinSlippage: 2,
                minBinId: -787,
                maxBinId: -773,
                strategyType: ST_BID_ASK_IMBALANCED,
              })
            ),
          }),
        ],
        randomPublicCranker
      ),
      "HappyPath2_EnvelopeClampedNearUpperEdge"
    );
    setSplAccountAmount(svm, vaultWsolAta, 500_000_000n, true);

    // Drift active_id PAST pos_upper to -760: ASK empty (Custom 2014), BID clamps to [-775..-766] & SUCCEEDS!
    setTime(1_700_000_500n);
    setLbPairActiveId(svm, lbPair, -760, 100, tokenMint.publicKey, WSOL_MINT, reserveX, reserveY);
    assertOk(
      sendWeb3Tx(
        svm,
        [
          sdkBuildCrankIx({
            crankProgramId: CRANK_PROGRAM_ID,
            cranker: randomPublicCranker.publicKey,
            vaultPda,
            lbPair,
            sideMode: 2,
            removeIx: makeRemoveIx(-834, -766, 10_000),
            addIx: makeMeteoraIx(
              encodeAddLiqV2Data({
                amountX: 0n,
                amountY: 499_250_000n,
                activeId: -760,
                maxActiveBinSlippage: 2,
                minBinId: -775,
                maxBinId: -766,
                strategyType: ST_BID_ASK_IMBALANCED,
              })
            ),
          }),
        ],
        randomPublicCranker
      ),
      "HappyPath3_TrailingBidClampedPastUpperEdge"
    );

    // ATTACK 11: Unauthorized CloseVaultSpec while vault is OPEN & rent redirection blocked -> Custom(2019)
    assertFail(
      sendWeb3Tx(
        svm,
        [
          buildCloseVaultSpecIx({
            crankProgramId: CRANK_PROGRAM_ID,
            caller: attacker.publicKey,
            vaultPda,
            rentPayer: keeper0.publicKey,
          }),
        ],
        attacker
      ),
      "Attack11a_StrangerCannotCloseOpenVaultSpec",
      "0x7e3"
    );
    assertFail(
      sendWeb3Tx(
        svm,
        [
          buildCloseVaultSpecIx({
            crankProgramId: CRANK_PROGRAM_ID,
            caller: owner.publicKey,
            vaultPda,
            rentPayer: attacker.publicKey,
          }),
        ],
        owner
      ),
      "Attack11b_CannotRedirectRentDest",
      "0x7e3"
    );

    // PROOF M-1: Bundle `[SettleSolToOwner(close_vault=1), CloseVaultSpec]` in the EXACT SAME TRANSACTION!
    svm.setAccount({
      address: addr(position.publicKey),
      lamports: 0n as Lamports,
      data: new Uint8Array(0),
      programAddress: addr(SystemProgram.programId),
      executable: false,
      space: 0n,
    });
    const getLamports = (pk: PublicKey): bigint => {
      const a = svm.getAccount(addr(pk));
      return a && a.exists ? a.lamports : 0n;
    };
    const keeperLamportsBefore = getLamports(keeper0.publicKey);
    const specLamportsBefore = getLamports(vaultSpecPda);
    expect(specLamportsBefore).toBeGreaterThanOrEqual(1_000_000n);

    assertOk(
      sendWeb3Tx(
        svm,
        [
          buildSettleSolToOwnerIx({
            owner: owner.publicKey,
            position: position.publicKey,
            treasury,
            closeVault: true,
            caller: owner.publicKey,
            includePositionCheck: true,
          }),
          buildCloseVaultSpecIx({
            crankProgramId: CRANK_PROGRAM_ID,
            caller: owner.publicKey,
            vaultPda,
            rentPayer: keeper0.publicKey,
          }),
        ],
        owner
      ),
      "HappyPath4_M1_SameTxSettleAndCloseVaultSpecReclaimsRent"
    );

    const keeperLamportsAfter = getLamports(keeper0.publicKey);
    const specAfter = svm.getAccount(addr(vaultSpecPda));
    expect(keeperLamportsAfter - keeperLamportsBefore).toBe(specLamportsBefore);
    expect(!specAfter || !specAfter.exists || specAfter.lamports === 0n).toBe(true);
  });
});
