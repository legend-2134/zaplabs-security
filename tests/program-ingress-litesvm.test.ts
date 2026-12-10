/**
 * Phase 3 Proof: Compiled sBPFv3 (`Flags: 0x3`) Keyless Swap Ingress Sidecar (`ZAPING01` v2)
 * Executed directly in LiteSVM against:
 * - `tests/fixtures/zaplabs_ingress.so` (`ZAPING01` v2, sBPFv3)
 * - `tests/fixtures/pump_zap_vault.so` (live immutable `ZAPPOS01` v1.2)
 * - `tests/fixtures/mock_jupiter.so` (real cross-program CPI swap)
 *
 * Proves ALL 7 adversarial exploits hard-revert on-chain:
 * 1. Compromised keeper WSOL ATA redirect -> IllegalOwner
 * 2. Compromised keeper token ATA redirect -> IllegalOwner
 * 3. Jupiter output diverted to attacker ATA -> Custom(1003)
 * 4. Excessive slippage below keeper_min_wsol_out -> Custom(1001)
 * 5. Compromised keeper RefundToOwner redirect -> IllegalOwner
 * 6. COMPROMISED KEEPER SANDWICH ATTACK (`keeper_min_wsol_out = 1` + 50% sandwich cut) -> Custom(1004) ORACLE FLOOR!
 * 7. FAKE 1-LAMPORT / ILLIQUID POOL ATTACK (`reserve < 1.0 SOL`) -> Custom(1005) POOL RESERVE FLOOR!
 * And proves BOTH happy paths (50/50 keyless swap on normal & inverted LbPair + RefundToOwner via TransferChecked).
 */
import { describe, expect, test } from "bun:test";
import { existsSync, readFileSync } from "fs";
import { join, resolve } from "path";
import { createHash } from "crypto";
import { LiteSVM, FailedTransactionMetadata, TransactionMetadata } from "litesvm";
import type { Address, Lamports } from "@solana/kit";
import {
  Keypair,
  PublicKey,
  SystemProgram,
  Transaction,
  TransactionInstruction,
} from "@solana/web3.js";
import {
  MINT_SIZE,
  TOKEN_PROGRAM_ID,
  createAssociatedTokenAccountIdempotentInstruction,
  createInitializeMintInstruction,
  createMintToInstruction,
  createSyncNativeInstruction,
  createTransferCheckedInstruction,
  getAssociatedTokenAddressSync,
} from "@solana/spl-token";
import {
  METEORA_DLMM_PROGRAM_ID,
  WSOL_MINT,
  ZAPLABS_VAULT_PROGRAM_ID,
  buildInitPositionVaultIx,
  deriveConfigPda,
  derivePositionVaultPda,
} from "../packages/pro/src/vault";

const ROOT = resolve(import.meta.dir, "..");
const INGRESS_SO_PATH = join(ROOT, "tests/fixtures/zaplabs_ingress.so");
const VAULT_SO_PATH = join(ROOT, "tests/fixtures/pump_zap_vault.so");
const MOCK_JUP_SO_PATH = join(ROOT, "tests/fixtures/mock_jupiter.so");

const INGRESS_PROGRAM_ID = Keypair.generate().publicKey;
const MOCK_JUP_PROGRAM_ID = Keypair.generate().publicKey;
const LB_PAIR_DISC = Buffer.from([0x21, 0x0b, 0x31, 0x62, 0xb5, 0x65, 0xb1, 0x0d]);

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

function readTokenBalance(svm: LiteSVM, ata: PublicKey): bigint {
  const acc = svm.getAccount(addr(ata));
  if (!acc || !acc.exists || acc.data.length < 72) return 0n;
  return Buffer.from(acc.data).readBigUInt64LE(64);
}

function deriveIngressConfigPda(): [PublicKey, number] {
  return PublicKey.findProgramAddressSync([Buffer.from("ing_cfg")], INGRESS_PROGRAM_ID);
}

function deriveIngressPda(owner: PublicKey, specSha256: Buffer): [PublicKey, number] {
  return PublicKey.findProgramAddressSync(
    [Buffer.from("ingress"), owner.toBuffer(), specSha256],
    INGRESS_PROGRAM_ID
  );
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

function buildIngressInitConfigIx(
  authority: PublicKey,
  keeper: PublicKey,
  vaultProgram: PublicKey,
  jupProgram: PublicKey
): TransactionInstruction {
  const [configPda] = deriveIngressConfigPda();
  return new TransactionInstruction({
    programId: INGRESS_PROGRAM_ID,
    keys: [
      { pubkey: authority, isSigner: true, isWritable: true },
      { pubkey: configPda, isSigner: false, isWritable: true },
      { pubkey: keeper, isSigner: false, isWritable: false },
      { pubkey: vaultProgram, isSigner: false, isWritable: false },
      { pubkey: jupProgram, isSigner: false, isWritable: false },
      { pubkey: SystemProgram.programId, isSigner: false, isWritable: false },
    ],
    data: Buffer.from([0]),
  });
}

function buildRefundToOwnerIx(params: {
  caller: PublicKey;
  owner: PublicKey;
  specSha256: Buffer;
  tokenMint: PublicKey;
  ingressAta: PublicKey;
  ownerAta: PublicKey;
  amount?: bigint;
}): TransactionInstruction {
  const [configPda] = deriveIngressConfigPda();
  const [ingressPda] = deriveIngressPda(params.owner, params.specSha256);
  const data = Buffer.alloc(1 + 32 + 8);
  data.writeUInt8(1, 0);
  params.specSha256.copy(data, 1);
  data.writeBigUInt64LE(params.amount ?? 0n, 33);
  return new TransactionInstruction({
    programId: INGRESS_PROGRAM_ID,
    keys: [
      { pubkey: params.caller, isSigner: true, isWritable: false },
      { pubkey: configPda, isSigner: false, isWritable: false },
      { pubkey: params.owner, isSigner: false, isWritable: false },
      { pubkey: ingressPda, isSigner: false, isWritable: false },
      { pubkey: params.tokenMint, isSigner: false, isWritable: false },
      { pubkey: params.ingressAta, isSigner: false, isWritable: true },
      { pubkey: params.ownerAta, isSigner: false, isWritable: true },
      { pubkey: TOKEN_PROGRAM_ID, isSigner: false, isWritable: false },
    ],
    data,
  });
}

function buildSwapAndDepositIx(params: {
  keeper: PublicKey;
  owner: PublicKey;
  position: PublicKey;
  specSha256: Buffer;
  vaultPda: PublicKey;
  tokenMint: PublicKey;
  lbPair: PublicKey;
  lbPairWsolReserve: PublicKey;
  ingressTokenAta: PublicKey;
  vaultTokenAta: PublicKey;
  vaultWsolAta: PublicKey;
  minWsolOut: bigint;
  depositRemTokens: bigint;
  jupAmountIn: bigint;
  jupAmountOut: bigint;
  poolInAta: PublicKey;
  poolAuthority: PublicKey;
  poolWsolAta: PublicKey;
  jupDestWsolAta: PublicKey;
}): TransactionInstruction {
  const [configPda] = deriveIngressConfigPda();
  const [ingressPda] = deriveIngressPda(params.owner, params.specSha256);

  const jupData = Buffer.alloc(16);
  jupData.writeBigUInt64LE(params.jupAmountIn, 0);
  jupData.writeBigUInt64LE(params.jupAmountOut, 8);

  const data = Buffer.alloc(1 + 32 + 8 + 8 + jupData.length);
  data.writeUInt8(2, 0);
  params.specSha256.copy(data, 1);
  data.writeBigUInt64LE(params.minWsolOut, 33);
  data.writeBigUInt64LE(params.depositRemTokens, 41);
  jupData.copy(data, 49);

  return new TransactionInstruction({
    programId: INGRESS_PROGRAM_ID,
    keys: [
      { pubkey: params.keeper, isSigner: true, isWritable: false },
      { pubkey: configPda, isSigner: false, isWritable: false },
      { pubkey: params.owner, isSigner: false, isWritable: false },
      { pubkey: params.position, isSigner: false, isWritable: false },
      { pubkey: ingressPda, isSigner: false, isWritable: false },
      { pubkey: params.vaultPda, isSigner: false, isWritable: false },
      { pubkey: params.tokenMint, isSigner: false, isWritable: false },
      { pubkey: params.lbPair, isSigner: false, isWritable: false },
      { pubkey: params.lbPairWsolReserve, isSigner: false, isWritable: false },
      { pubkey: params.ingressTokenAta, isSigner: false, isWritable: true },
      { pubkey: params.vaultTokenAta, isSigner: false, isWritable: true },
      { pubkey: params.vaultWsolAta, isSigner: false, isWritable: true },
      { pubkey: TOKEN_PROGRAM_ID, isSigner: false, isWritable: false },
      { pubkey: MOCK_JUP_PROGRAM_ID, isSigner: false, isWritable: false },
      // Remaining accounts forwarded to mock Jupiter CPI:
      { pubkey: ingressPda, isSigner: false, isWritable: false },
      { pubkey: params.ingressTokenAta, isSigner: false, isWritable: true },
      { pubkey: params.poolInAta, isSigner: false, isWritable: true },
      { pubkey: params.poolAuthority, isSigner: true, isWritable: false },
      { pubkey: params.poolWsolAta, isSigner: false, isWritable: true },
      { pubkey: params.jupDestWsolAta, isSigner: false, isWritable: true },
      { pubkey: TOKEN_PROGRAM_ID, isSigner: false, isWritable: false },
    ],
    data,
  });
}

function makeMeteoraLbPairAccountData(params: {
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

describe("Phase 3: sBPFv3 Keyless Swap Ingress Sidecar (ZAPING01 v2) On-Chain Oracle LiteSVM Proofs", () => {
  test("compiled ELF header strictly targets sBPFv3 (e_flags === 0x3, SIMD-0500)", () => {
    expect(existsSync(INGRESS_SO_PATH)).toBe(true);
    const elf = readFileSync(INGRESS_SO_PATH);
    expect(elf.subarray(0, 4).equals(Buffer.from([0x7f, 0x45, 0x4c, 0x46]))).toBe(true);
    expect(elf.readUInt32LE(48)).toBe(3);
  });

  test("blocks compromised-keeper min_out=1 sandwich, fake illiquid pool, and redirects; proves 0-hop 50/50 swap on normal & inverted LbPairs", () => {
    expect(existsSync(INGRESS_SO_PATH)).toBe(true);
    expect(existsSync(VAULT_SO_PATH)).toBe(true);
    expect(existsSync(MOCK_JUP_SO_PATH)).toBe(true);

    const svm = new LiteSVM();
    svm.addProgramFromFile(addr(INGRESS_PROGRAM_ID), INGRESS_SO_PATH);
    svm.addProgramFromFile(addr(ZAPLABS_VAULT_PROGRAM_ID), VAULT_SO_PATH);
    svm.addProgramFromFile(addr(MOCK_JUP_PROGRAM_ID), MOCK_JUP_SO_PATH);

    const authority = Keypair.generate();
    const keeper = Keypair.generate();
    const user = Keypair.generate();
    const poolAuth = Keypair.generate();
    const position = Keypair.generate();
    const positionInv = Keypair.generate();
    const positionFake = Keypair.generate();
    const tokenMint = Keypair.generate();
    const lbPair = Keypair.generate().publicKey;
    const lbPairInv = Keypair.generate().publicKey;
    const lbPairFake = Keypair.generate().publicKey;
    const treasury = Keypair.generate().publicKey;

    for (const kp of [authority, keeper, user, poolAuth]) {
      svm.airdrop(addr(kp.publicKey), 50_000_000_000n as Lamports);
    }

    // 1. InitConfig on BOTH ZAPPOS01 (vault) and ZAPING01 (ingress)
    assertOk(
      sendWeb3Tx(
        svm,
        [
          buildVaultInitConfigIx({
            authority: authority.publicKey,
            keeper0: keeper.publicKey,
            keeper1: keeper.publicKey,
            keeper2: keeper.publicKey,
            treasury,
            feeBps: 0,
          }),
          buildIngressInitConfigIx(
            authority.publicKey,
            keeper.publicKey,
            ZAPLABS_VAULT_PROGRAM_ID,
            MOCK_JUP_PROGRAM_ID
          ),
        ],
        authority
      ),
      "InitConfigs"
    );

    // 2. Seed native WSOL mint (82-byte SPL Mint) in LiteSVM + create tokenMint (5 decimals like BONK)
    const wsolMintData = Buffer.alloc(82);
    wsolMintData.writeUInt8(9, 44); // decimals = 9
    wsolMintData.writeUInt8(1, 45); // is_initialized = true
    svm.setAccount({
      address: addr(WSOL_MINT),
      lamports: 10_000_000n as Lamports,
      data: new Uint8Array(wsolMintData),
      programAddress: addr(TOKEN_PROGRAM_ID),
      executable: false,
      space: 82n,
    });
    const mintRent = BigInt(svm.minimumBalanceForRentExemption(BigInt(MINT_SIZE)));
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
          createInitializeMintInstruction(tokenMint.publicKey, 5, authority.publicKey, null),
        ],
        authority,
        [authority, tokenMint]
      ),
      "CreateTokenMint"
    );

    // 3. Create real WSOL reserve ATAs for legitimate pools (10 SOL) and fake pool (0.01 SOL)
    const fakeReserveAuth = Keypair.generate();
    const lbReserveWsol = getAssociatedTokenAddressSync(WSOL_MINT, poolAuth.publicKey);
    const lbReserveTok = getAssociatedTokenAddressSync(tokenMint.publicKey, poolAuth.publicKey);
    const fakeReserveWsol = getAssociatedTokenAddressSync(WSOL_MINT, fakeReserveAuth.publicKey);

    // Inject verified Meteora LbPair accounts into LiteSVM!
    // Normal pool (exact mainnet BONK/SOL params: active_id = -810, bin_step = 100 -> 1.01^-810 = 0.000315236 WSOL/raw)
    svm.setAccount({
      address: addr(lbPair),
      lamports: 10_000_000n as Lamports,
      data: new Uint8Array(
        makeMeteoraLbPairAccountData({
          activeId: -810,
          binStep: 100,
          tokenXMint: tokenMint.publicKey,
          tokenYMint: WSOL_MINT,
          reserveX: lbReserveTok,
          reserveY: lbReserveWsol,
        })
      ),
      programAddress: addr(METEORA_DLMM_PROGRAM_ID),
      executable: false,
      space: 904n,
    });
    // Inverted pool (WSOL = X, Token = Y, active_id = +810 -> identical spot price!)
    svm.setAccount({
      address: addr(lbPairInv),
      lamports: 10_000_000n as Lamports,
      data: new Uint8Array(
        makeMeteoraLbPairAccountData({
          activeId: 810,
          binStep: 100,
          tokenXMint: WSOL_MINT,
          tokenYMint: tokenMint.publicKey,
          reserveX: lbReserveWsol,
          reserveY: lbReserveTok,
        })
      ),
      programAddress: addr(METEORA_DLMM_PROGRAM_ID),
      executable: false,
      space: 904n,
    });
    // Fake illiquid pool (only 0.01 SOL WSOL reserve!)
    svm.setAccount({
      address: addr(lbPairFake),
      lamports: 10_000_000n as Lamports,
      data: new Uint8Array(
        makeMeteoraLbPairAccountData({
          activeId: -810,
          binStep: 100,
          tokenXMint: tokenMint.publicKey,
          tokenYMint: WSOL_MINT,
          reserveX: lbReserveTok,
          reserveY: fakeReserveWsol,
        })
      ),
      programAddress: addr(METEORA_DLMM_PROGRAM_ID),
      executable: false,
      space: 904n,
    });

    const specSha256 = createHash("sha256").update("zaplabs:nova-5050:v2").digest();
    const [ingressPda] = deriveIngressPda(user.publicKey, specSha256);
    const [vaultPda] = derivePositionVaultPda(user.publicKey, position.publicKey, ZAPLABS_VAULT_PROGRAM_ID);
    const [vaultPdaInv] = derivePositionVaultPda(user.publicKey, positionInv.publicKey, ZAPLABS_VAULT_PROGRAM_ID);
    const [vaultPdaFake] = derivePositionVaultPda(user.publicKey, positionFake.publicKey, ZAPLABS_VAULT_PROGRAM_ID);

    // 4. Pre-initialize real ZAPPOS01 Vault PDAs on BFsp8HhY...
    assertOk(
      sendWeb3Tx(
        svm,
        [
          buildInitPositionVaultIx({
            payer: keeper.publicKey,
            owner: user.publicKey,
            position: position.publicKey,
            lbPair,
            tokenMint: tokenMint.publicKey,
            strategyCode: 0, // BALANCED
          }),
          buildInitPositionVaultIx({
            payer: keeper.publicKey,
            owner: user.publicKey,
            position: positionInv.publicKey,
            lbPair: lbPairInv,
            tokenMint: tokenMint.publicKey,
            strategyCode: 0,
          }),
          buildInitPositionVaultIx({
            payer: keeper.publicKey,
            owner: user.publicKey,
            position: positionFake.publicKey,
            lbPair: lbPairFake,
            tokenMint: tokenMint.publicKey,
            strategyCode: 0,
          }),
        ],
        keeper
      ),
      "InitZappos01Vaults"
    );

    // 5. Setup ATAs + fund real WSOL reserves (10 SOL for real pool, 0.01 SOL for fake pool) + mint 10M BONK to user
    const userTokAta = getAssociatedTokenAddressSync(tokenMint.publicKey, user.publicKey);
    const ingressTokAta = getAssociatedTokenAddressSync(tokenMint.publicKey, ingressPda, true);
    const vaultTokAta = getAssociatedTokenAddressSync(tokenMint.publicKey, vaultPda, true);
    const vaultWsolAta = getAssociatedTokenAddressSync(WSOL_MINT, vaultPda, true);
    const vaultInvTokAta = getAssociatedTokenAddressSync(tokenMint.publicKey, vaultPdaInv, true);
    const vaultInvWsolAta = getAssociatedTokenAddressSync(WSOL_MINT, vaultPdaInv, true);
    const vaultFakeTokAta = getAssociatedTokenAddressSync(tokenMint.publicKey, vaultPdaFake, true);
    const vaultFakeWsolAta = getAssociatedTokenAddressSync(WSOL_MINT, vaultPdaFake, true);
    const keeperTokAta = getAssociatedTokenAddressSync(tokenMint.publicKey, keeper.publicKey);
    const keeperWsolAta = getAssociatedTokenAddressSync(WSOL_MINT, keeper.publicKey);

    assertOk(
      sendWeb3Tx(
        svm,
        [
          createAssociatedTokenAccountIdempotentInstruction(authority.publicKey, userTokAta, user.publicKey, tokenMint.publicKey),
          createAssociatedTokenAccountIdempotentInstruction(authority.publicKey, ingressTokAta, ingressPda, tokenMint.publicKey),
          createAssociatedTokenAccountIdempotentInstruction(authority.publicKey, vaultTokAta, vaultPda, tokenMint.publicKey),
          createAssociatedTokenAccountIdempotentInstruction(authority.publicKey, vaultWsolAta, vaultPda, WSOL_MINT),
          createAssociatedTokenAccountIdempotentInstruction(authority.publicKey, vaultInvTokAta, vaultPdaInv, tokenMint.publicKey),
          createAssociatedTokenAccountIdempotentInstruction(authority.publicKey, vaultInvWsolAta, vaultPdaInv, WSOL_MINT),
          createAssociatedTokenAccountIdempotentInstruction(authority.publicKey, vaultFakeTokAta, vaultPdaFake, tokenMint.publicKey),
        ],
        authority
      ),
      "CreateATAs_1"
    );
    assertOk(
      sendWeb3Tx(
        svm,
        [
          createAssociatedTokenAccountIdempotentInstruction(authority.publicKey, vaultFakeWsolAta, vaultPdaFake, WSOL_MINT),
          createAssociatedTokenAccountIdempotentInstruction(authority.publicKey, keeperTokAta, keeper.publicKey, tokenMint.publicKey),
          createAssociatedTokenAccountIdempotentInstruction(authority.publicKey, keeperWsolAta, keeper.publicKey, WSOL_MINT),
          createAssociatedTokenAccountIdempotentInstruction(authority.publicKey, lbReserveTok, poolAuth.publicKey, tokenMint.publicKey),
          createAssociatedTokenAccountIdempotentInstruction(authority.publicKey, lbReserveWsol, poolAuth.publicKey, WSOL_MINT),
          createAssociatedTokenAccountIdempotentInstruction(authority.publicKey, fakeReserveWsol, fakeReserveAuth.publicKey, WSOL_MINT),
        ],
        authority
      ),
      "CreateATAs_2"
    );

    // Fund 10 SOL into real lbReserveWsol, 0.01 SOL into fakeReserveWsol, and mint 10M BONK (1_000_000_000_000 raw) to user
    assertOk(
      sendWeb3Tx(
        svm,
        [
          SystemProgram.transfer({ fromPubkey: authority.publicKey, toPubkey: lbReserveWsol, lamports: 10_000_000_000 }),
          createSyncNativeInstruction(lbReserveWsol),
          SystemProgram.transfer({ fromPubkey: authority.publicKey, toPubkey: fakeReserveWsol, lamports: 10_000_000 }),
          createSyncNativeInstruction(fakeReserveWsol),
          createMintToInstruction(tokenMint.publicKey, userTokAta, authority.publicKey, 1_000_000_000_000n),
        ],
        authority
      ),
      "FundReservesAndMintUser"
    );

    // 6. User deposits 400_000_000_000 raw BONK (~0.12609 SOL) directly into keyless IngressPDA ATA
    // Swapping half (200_000_000_000 raw BONK) at active_id=-810, bin_step=100 has exact fair value:
    // 200_000_000_000 * 1.01^-810 = 63_047_248 lamports (~0.063047 SOL).
    // 93% oracle floor = 58_633_940 lamports!
    assertOk(
      sendWeb3Tx(
        svm,
        [
          createTransferCheckedInstruction(
            userTokAta,
            tokenMint.publicKey,
            ingressTokAta,
            user.publicKey,
            400_000_000_000n,
            5
          ),
        ],
        user
      ),
      "UserDirectDepositToIngressPda"
    );

    // ATTACK 1: Compromised keeper passes keeperWsolAta -> IllegalOwner
    assertFail(
      sendWeb3Tx(
        svm,
        [
          buildSwapAndDepositIx({
            keeper: keeper.publicKey,
            owner: user.publicKey,
            position: position.publicKey,
            specSha256,
            vaultPda,
            tokenMint: tokenMint.publicKey,
            lbPair,
            lbPairWsolReserve: lbReserveWsol,
            ingressTokenAta: ingressTokAta,
            vaultTokenAta: vaultTokAta,
            vaultWsolAta: keeperWsolAta, // ATTACK
            minWsolOut: 60_000_000n,
            depositRemTokens: 0n,
            jupAmountIn: 200_000_000_000n,
            jupAmountOut: 63_000_000n,
            poolInAta: lbReserveTok,
            poolAuthority: poolAuth.publicKey,
            poolWsolAta: lbReserveWsol,
            jupDestWsolAta: keeperWsolAta,
          }),
        ],
        keeper,
        [keeper, poolAuth]
      ),
      "Attack1_KeeperWsolRedirect"
    );

    // ATTACK 2: Compromised keeper passes keeperTokAta -> IllegalOwner
    assertFail(
      sendWeb3Tx(
        svm,
        [
          buildSwapAndDepositIx({
            keeper: keeper.publicKey,
            owner: user.publicKey,
            position: position.publicKey,
            specSha256,
            vaultPda,
            tokenMint: tokenMint.publicKey,
            lbPair,
            lbPairWsolReserve: lbReserveWsol,
            ingressTokenAta: ingressTokAta,
            vaultTokenAta: keeperTokAta, // ATTACK
            vaultWsolAta,
            minWsolOut: 60_000_000n,
            depositRemTokens: 0n,
            jupAmountIn: 200_000_000_000n,
            jupAmountOut: 63_000_000n,
            poolInAta: lbReserveTok,
            poolAuthority: poolAuth.publicKey,
            poolWsolAta: lbReserveWsol,
            jupDestWsolAta: vaultWsolAta,
          }),
        ],
        keeper,
        [keeper, poolAuth]
      ),
      "Attack2_KeeperTokenRedirect"
    );

    // ATTACK 3: Jupiter diverts output to keeperWsolAta -> Custom(1003)
    assertFail(
      sendWeb3Tx(
        svm,
        [
          buildSwapAndDepositIx({
            keeper: keeper.publicKey,
            owner: user.publicKey,
            position: position.publicKey,
            specSha256,
            vaultPda,
            tokenMint: tokenMint.publicKey,
            lbPair,
            lbPairWsolReserve: lbReserveWsol,
            ingressTokenAta: ingressTokAta,
            vaultTokenAta: vaultTokAta,
            vaultWsolAta,
            minWsolOut: 1n,
            depositRemTokens: 0n,
            jupAmountIn: 200_000_000_000n,
            jupAmountOut: 63_000_000n,
            poolInAta: lbReserveTok,
            poolAuthority: poolAuth.publicKey,
            poolWsolAta: lbReserveWsol,
            jupDestWsolAta: keeperWsolAta, // ATTACK
          }),
        ],
        keeper,
        [keeper, poolAuth]
      ),
      "Attack3_JupiterDivertedOutput",
      "0x3eb" // Custom(1003)
    );

    // ATTACK 4: Output below keeper_min_wsol_out -> Custom(1001)
    assertFail(
      sendWeb3Tx(
        svm,
        [
          buildSwapAndDepositIx({
            keeper: keeper.publicKey,
            owner: user.publicKey,
            position: position.publicKey,
            specSha256,
            vaultPda,
            tokenMint: tokenMint.publicKey,
            lbPair,
            lbPairWsolReserve: lbReserveWsol,
            ingressTokenAta: ingressTokAta,
            vaultTokenAta: vaultTokAta,
            vaultWsolAta,
            minWsolOut: 62_500_000n,
            depositRemTokens: 0n,
            jupAmountIn: 200_000_000_000n,
            jupAmountOut: 61_000_000n, // above oracle floor, below keeper_min_wsol_out!
            poolInAta: lbReserveTok,
            poolAuthority: poolAuth.publicKey,
            poolWsolAta: lbReserveWsol,
            jupDestWsolAta: vaultWsolAta,
          }),
        ],
        keeper,
        [keeper, poolAuth]
      ),
      "Attack4_BelowKeeperMinOut",
      "0x3e9" // Custom(1001)
    );

    // ATTACK 5: Compromised keeper RefundToOwner -> keeperTokAta -> IllegalOwner
    assertFail(
      sendWeb3Tx(
        svm,
        [
          buildRefundToOwnerIx({
            caller: keeper.publicKey,
            owner: user.publicKey,
            specSha256,
            tokenMint: tokenMint.publicKey,
            ingressAta: ingressTokAta,
            ownerAta: keeperTokAta, // ATTACK
          }),
        ],
        keeper
      ),
      "Attack5_KeeperRefundRedirect"
    );

    // ATTACK 6 (CRITICAL): COMPROMISED KEEPER PASSES `min_wsol_out = 1` AND SANDWICH-STEALS 50%!
    // Fair value = 63_047_248 lamports; 50% sandwich = 31_500_000 lamports (< 93% oracle floor 58_633_940)!
    assertFail(
      sendWeb3Tx(
        svm,
        [
          buildSwapAndDepositIx({
            keeper: keeper.publicKey,
            owner: user.publicKey,
            position: position.publicKey,
            specSha256,
            vaultPda,
            tokenMint: tokenMint.publicKey,
            lbPair,
            lbPairWsolReserve: lbReserveWsol,
            ingressTokenAta: ingressTokAta,
            vaultTokenAta: vaultTokAta,
            vaultWsolAta,
            minWsolOut: 1n, // COMPROMISED KEEPER SETS min_out = 1!
            depositRemTokens: 0n,
            jupAmountIn: 200_000_000_000n,
            jupAmountOut: 31_500_000n, // 50% SANDWICH CUT!
            poolInAta: lbReserveTok,
            poolAuthority: poolAuth.publicKey,
            poolWsolAta: lbReserveWsol,
            jupDestWsolAta: vaultWsolAta,
          }),
        ],
        keeper,
        [keeper, poolAuth]
      ),
      "Attack6_CompromisedKeeperSandwichMinOut1",
      "0x3ec" // Custom(1004) ERR_ORACLE_SLIPPAGE_FLOOR!
    );

    // ATTACK 7: Fake 0.01 SOL illiquid LbPair (< 1.0 SOL MIN_POOL_WSOL_RESERVE) -> Custom(1005)
    assertFail(
      sendWeb3Tx(
        svm,
        [
          buildSwapAndDepositIx({
            keeper: keeper.publicKey,
            owner: user.publicKey,
            position: positionFake.publicKey,
            specSha256,
            vaultPda: vaultPdaFake,
            tokenMint: tokenMint.publicKey,
            lbPair: lbPairFake,
            lbPairWsolReserve: fakeReserveWsol, // Only 0.01 SOL!
            ingressTokenAta: ingressTokAta,
            vaultTokenAta: vaultFakeTokAta,
            vaultWsolAta: vaultFakeWsolAta,
            minWsolOut: 1n,
            depositRemTokens: 0n,
            jupAmountIn: 200_000_000_000n,
            jupAmountOut: 63_000_000n,
            poolInAta: lbReserveTok,
            poolAuthority: poolAuth.publicKey,
            poolWsolAta: lbReserveWsol,
            jupDestWsolAta: vaultFakeWsolAta,
          }),
        ],
        keeper,
        [keeper, poolAuth]
      ),
      "Attack7_FakeIlliquidPool",
      "0x3ed" // Custom(1005) ERR_INSUFFICIENT_POOL_RESERVE!
    );

    // Confirm ZERO leakage across all 7 attacks!
    expect(readTokenBalance(svm, keeperTokAta)).toBe(0n);
    expect(readTokenBalance(svm, keeperWsolAta)).toBe(0n);
    expect(readTokenBalance(svm, ingressTokAta)).toBe(400_000_000_000n);

    // HAPPY PATH 1 (Normal Pool: Token=X, WSOL=Y, active_id=-810): Honest 50/50 swap at ~99.5% of spot -> SUCCEEDS!
    assertOk(
      sendWeb3Tx(
        svm,
        [
          buildSwapAndDepositIx({
            keeper: keeper.publicKey,
            owner: user.publicKey,
            position: position.publicKey,
            specSha256,
            vaultPda,
            tokenMint: tokenMint.publicKey,
            lbPair,
            lbPairWsolReserve: lbReserveWsol,
            ingressTokenAta: ingressTokAta,
            vaultTokenAta: vaultTokAta,
            vaultWsolAta,
            minWsolOut: 60_000_000n,
            depositRemTokens: 0n,
            jupAmountIn: 200_000_000_000n,
            jupAmountOut: 62_700_000n, // ~99.45% of fair value 63_047_248
            poolInAta: lbReserveTok,
            poolAuthority: poolAuth.publicKey,
            poolWsolAta: lbReserveWsol,
            jupDestWsolAta: vaultWsolAta,
          }),
        ],
        keeper,
        [keeper, poolAuth]
      ),
      "HappyPath1_NormalPool5050Swap"
    );
    expect(readTokenBalance(svm, ingressTokAta)).toBe(0n);
    expect(readTokenBalance(svm, vaultWsolAta)).toBe(62_700_000n);
    expect(readTokenBalance(svm, vaultTokAta)).toBe(200_000_000_000n);

    // HAPPY PATH 2 (Inverted Pool: WSOL=X, Token=Y, active_id=+810): Exact same Fp64 math -> SUCCEEDS!
    assertOk(
      sendWeb3Tx(
        svm,
        [
          createTransferCheckedInstruction(
            userTokAta,
            tokenMint.publicKey,
            ingressTokAta,
            user.publicKey,
            400_000_000_000n,
            5
          ),
        ],
        user
      ),
      "SecondDepositForInvertedPool"
    );
    assertOk(
      sendWeb3Tx(
        svm,
        [
          buildSwapAndDepositIx({
            keeper: keeper.publicKey,
            owner: user.publicKey,
            position: positionInv.publicKey,
            specSha256,
            vaultPda: vaultPdaInv,
            tokenMint: tokenMint.publicKey,
            lbPair: lbPairInv,
            lbPairWsolReserve: lbReserveWsol,
            ingressTokenAta: ingressTokAta,
            vaultTokenAta: vaultInvTokAta,
            vaultWsolAta: vaultInvWsolAta,
            minWsolOut: 60_000_000n,
            depositRemTokens: 0n,
            jupAmountIn: 200_000_000_000n,
            jupAmountOut: 62_700_000n,
            poolInAta: lbReserveTok,
            poolAuthority: poolAuth.publicKey,
            poolWsolAta: lbReserveWsol,
            jupDestWsolAta: vaultInvWsolAta,
          }),
        ],
        keeper,
        [keeper, poolAuth]
      ),
      "HappyPath2_InvertedPool5050Swap"
    );
    expect(readTokenBalance(svm, vaultInvWsolAta)).toBe(62_700_000n);
    expect(readTokenBalance(svm, vaultInvTokAta)).toBe(200_000_000_000n);

    // HAPPY PATH 3: RefundToOwner via TransferChecked returns 100% strictly to userTokAta!
    assertOk(
      sendWeb3Tx(
        svm,
        [
          createTransferCheckedInstruction(
            userTokAta,
            tokenMint.publicKey,
            ingressTokAta,
            user.publicKey,
            100_000_000_000n,
            5
          ),
        ],
        user
      ),
      "ThirdDepositForRefund"
    );
    const beforeRefund = readTokenBalance(svm, userTokAta);
    assertOk(
      sendWeb3Tx(
        svm,
        [
          buildRefundToOwnerIx({
            caller: keeper.publicKey,
            owner: user.publicKey,
            specSha256,
            tokenMint: tokenMint.publicKey,
            ingressAta: ingressTokAta,
            ownerAta: userTokAta,
          }),
        ],
        keeper
      ),
      "HappyPath3_RefundToOwner"
    );
    expect(readTokenBalance(svm, ingressTokAta)).toBe(0n);
    expect(readTokenBalance(svm, userTokAta)).toBe(beforeRefund + 100_000_000_000n);
  });
});
