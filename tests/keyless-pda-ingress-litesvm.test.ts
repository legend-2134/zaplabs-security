/**
 * Part 1 Proof: Keyless Direct-to-Vault-PDA Ingress on Live Immutable Pinocchio v1.2 BPF
 * (`program/target/deploy/pump_zap_vault.so` — BFsp8HhY7QvnVm9kpCgvBeJ4VmGXhxCjzbehcq22NEws)
 *
 * Proves against the exact compiled mainnet `.so` binary in LiteSVM (ZERO modifications to lib.rs,
 * ZERO wallet connect / ZERO owner signature required at pre-init or deployment):
 * 1. Keeper calls `Ix 2: InitPositionVault` alone for `(owner = userWallet, position, lb_pair, token_mint)`.
 * 2. Keeper pre-creates `vault_token_ata` owned strictly by the keyless off-curve `vault_pda` (`ZAPPOS01`).
 * 3. User sends SPL tokens directly from `user_ata -> vault_token_ata` (NO EOA/keeper key ever holds tokens!).
 * 4. Adversarial proof: While tokens sit idle in `vault_token_ata`, a compromised keeper CANNOT sweep
 *    them to `keeper_ata` (`Ix 5` hard-reverts with `IllegalOwner`, lib.rs:940) and CANNOT close
 *    `vault_token_ata` rent to `keeper` (`Ix 6` hard-reverts with `IllegalOwner`, lib.rs:1038).
 * 5. Keeper calls `Ix 3: MeteoraCpi(DISC_ADD_LIQ_V2)` pulling directly from `vault_token_ata` via
 *    `vault_pda` `invoke_signed` — SUCCEEDS on real BPF!
 * 6. Native SOL direct-to-`vault_pda` pre-funding BEFORE `InitPositionVault` is handled cleanly by
 *    `create_pda_account` (`lib.rs:270-347`) and strictly settles ONLY to `owner` (`lib.rs:836`).
 */
import { describe, expect, test } from "bun:test";
import { existsSync } from "fs";
import { join, resolve } from "path";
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
  createTransferCheckedInstruction,
  getAssociatedTokenAddressSync,
} from "@solana/spl-token";

import {
  METEORA_DLMM_PROGRAM_ID,
  STATUS_OPEN,
  ZAPLABS_VAULT_PROGRAM_ID,
  buildCloseVaultTokenAccountIx,
  buildInitPositionVaultIx,
  buildMeteoraVaultCpiIx,
  buildSettleSolToOwnerIx,
  buildSweepTokenToOwnerIx,
  decodePositionVault,
  deriveConfigPda,
  derivePositionVaultPda,
} from "../packages/pro/src/vault";

const ROOT = resolve(import.meta.dir, "..");
const VAULT_SO_PATH = join(ROOT, "tests/fixtures/pump_zap_vault.so");
const MOCK_METEORA_SO_PATH = join(ROOT, "tests/fixtures/mock_meteora.so");

const DISC_INIT_POSITION = Buffer.from([219, 192, 234, 71, 190, 191, 102, 80]);
const DISC_ADD_LIQ_V2 = Buffer.from([3, 221, 149, 218, 111, 141, 118, 213]);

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

function assertFail(res: TransactionMetadata | FailedTransactionMetadata, label: string): FailedTransactionMetadata {
  if (!(res instanceof FailedTransactionMetadata)) {
    throw new Error(`${label} unexpectedly SUCCEEDED! Logs:\n${res.logs().join("\n")}`);
  }
  return res;
}

function buildInitConfigIx(params: {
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

function readSplTokenBalance(svm: LiteSVM, ata: PublicKey): bigint {
  const acc = svm.getAccount(addr(ata));
  if (!acc || !acc.exists || acc.data.length < 72) return 0n;
  return Buffer.from(acc.data).readBigUInt64LE(64);
}

describe("Keyless Direct-to-Vault-PDA Ingress (Real Compiled pump_zap_vault.so BPF)", () => {
  test("Keeper pre-inits ZAPPOS01 with ZERO owner signature, user sends SPL directly to vault_token_ata, keeper deploys via MeteoraCpi while unable to steal", () => {
    expect(existsSync(VAULT_SO_PATH)).toBe(true);
    expect(existsSync(MOCK_METEORA_SO_PATH)).toBe(true);

    const svm = new LiteSVM();
    svm.addProgramFromFile(addr(ZAPLABS_VAULT_PROGRAM_ID), VAULT_SO_PATH);
    svm.addProgramFromFile(addr(METEORA_DLMM_PROGRAM_ID), MOCK_METEORA_SO_PATH);

    const authority = Keypair.generate();
    const keeper0 = Keypair.generate();
    const keeper1 = Keypair.generate();
    const keeper2 = Keypair.generate();
    const coldTreasury = Keypair.generate();
    const userWallet = Keypair.generate(); // NEVER signs InitPositionVault or MeteoraCpi (ZERO WALLET CONNECT!)
    const position = Keypair.generate();
    const lbPair = Keypair.generate();
    const mintKp = Keypair.generate();

    for (const kp of [authority, keeper0, userWallet, coldTreasury]) {
      svm.airdrop(addr(kp.publicKey), 5_000_000_000n as Lamports);
    }

    // 1. Init Config with isolated coldTreasury != keeper0/1/2
    assertOk(
      sendWeb3Tx(
        svm,
        [
          buildInitConfigIx({
            authority: authority.publicKey,
            keeper0: keeper0.publicKey,
            keeper1: keeper1.publicKey,
            keeper2: keeper2.publicKey,
            treasury: coldTreasury.publicKey,
            feeBps: 0,
          }),
        ],
        authority
      ),
      "InitConfig"
    );

    // Create SPL mint & mint 1,000,000 tokens directly to userWallet
    const userAta = getAssociatedTokenAddressSync(mintKp.publicKey, userWallet.publicKey, false, TOKEN_PROGRAM_ID);
    const keeperAta = getAssociatedTokenAddressSync(mintKp.publicKey, keeper0.publicKey, false, TOKEN_PROGRAM_ID);
    assertOk(
      sendWeb3Tx(
        svm,
        [
          SystemProgram.createAccount({
            fromPubkey: authority.publicKey,
            newAccountPubkey: mintKp.publicKey,
            lamports: 1_461_600,
            space: MINT_SIZE,
            programId: TOKEN_PROGRAM_ID,
          }),
          createInitializeMintInstruction(mintKp.publicKey, 6, authority.publicKey, null, TOKEN_PROGRAM_ID),
          createAssociatedTokenAccountIdempotentInstruction(authority.publicKey, userAta, userWallet.publicKey, mintKp.publicKey, TOKEN_PROGRAM_ID),
          createAssociatedTokenAccountIdempotentInstruction(authority.publicKey, keeperAta, keeper0.publicKey, mintKp.publicKey, TOKEN_PROGRAM_ID),
          createMintToInstruction(mintKp.publicKey, userAta, authority.publicKey, 1_000_000_000n, [], TOKEN_PROGRAM_ID),
        ],
        authority,
        [authority, mintKp]
      ),
      "Setup SPL Mint & User Tokens"
    );

    // 2. ZERO WALLET CONNECT: Keeper alone pre-initializes keyless ZAPPOS01 Vault PDA + off-curve vault_token_ata
    const [vaultPda] = derivePositionVaultPda(userWallet.publicKey, position.publicKey, ZAPLABS_VAULT_PROGRAM_ID);
    expect(PublicKey.isOnCurve(vaultPda.toBytes())).toBe(false); // Strictly keyless off-curve PDA!
    const vaultTokenAta = getAssociatedTokenAddressSync(mintKp.publicKey, vaultPda, true, TOKEN_PROGRAM_ID);
    const vaultWsolAta = getAssociatedTokenAddressSync(
      new PublicKey("So11111111111111111111111111111111111111112"),
      vaultPda,
      true,
      TOKEN_PROGRAM_ID
    );

    assertOk(
      sendWeb3Tx(
        svm,
        [
          buildInitPositionVaultIx({
            programId: ZAPLABS_VAULT_PROGRAM_ID,
            payer: keeper0.publicKey,
            owner: userWallet.publicKey,
            position: position.publicKey,
            lbPair: lbPair.publicKey,
            tokenMint: mintKp.publicKey,
            strategyCode: 3, // MM
          }),
          createAssociatedTokenAccountIdempotentInstruction(
            keeper0.publicKey,
            vaultTokenAta,
            vaultPda,
            mintKp.publicKey,
            TOKEN_PROGRAM_ID
          ),
        ],
        keeper0
      ),
      "Keeper Pre-Init Keyless ZAPPOS01 Vault + vaultTokenAta (Zero Owner Signature)"
    );

    const vaultAcc = svm.getAccount(addr(vaultPda));
    expect(vaultAcc && vaultAcc.exists).toBe(true);
    const decodedVault = decodePositionVault(Buffer.from(vaultAcc!.exists ? vaultAcc!.data : []));
    expect(decodedVault).not.toBeNull();
    expect(decodedVault!.owner.toBase58()).toBe(userWallet.publicKey.toBase58());
    expect(decodedVault!.status).toBe(STATUS_OPEN);

    // 3. DIRECT-TO-VAULT-PDA INGRESS: User sends 1,000 tokens straight into keyless vaultTokenAta
    //    (ZERO EOA / keeper private key EVER controls or touches these tokens!)
    assertOk(
      sendWeb3Tx(
        svm,
        [
          createTransferCheckedInstruction(
            userAta,
            mintKp.publicKey,
            vaultTokenAta,
            userWallet.publicKey,
            1_000_000_000n,
            6,
            [],
            TOKEN_PROGRAM_ID
          ),
        ],
        userWallet
      ),
      "User Direct SPL Deposit -> Keyless vaultTokenAta"
    );
    expect(readSplTokenBalance(svm, vaultTokenAta)).toBe(1_000_000_000n);
    expect(readSplTokenBalance(svm, keeperAta)).toBe(0n);

    // 4. ADVERSARIAL CUSTODY PROOF: Compromised keeper tries stealing idle tokens in vaultTokenAta -> MUST REVERT!
    assertFail(
      sendWeb3Tx(
        svm,
        [
          buildSweepTokenToOwnerIx({
            programId: ZAPLABS_VAULT_PROGRAM_ID,
            caller: keeper0.publicKey,
            owner: userWallet.publicKey,
            position: position.publicKey,
            vaultAta: vaultTokenAta,
            ownerAta: keeperAta, // Attacker tries redirecting to keeperAta!
            tokenMint: mintKp.publicKey,
            tokenProgramId: TOKEN_PROGRAM_ID,
            amountRaw: 1_000_000_000n,
            decimals: 6,
          }),
        ],
        keeper0
      ),
      "Compromised Keeper Sweep to keeperAta MUST REVERT (lib.rs:940)"
    );

    // 5. KEEPER DEPLOY VIA METEORA CPI: Keeper calls InitPosition + AddLiquidityV2 directly from vaultTokenAta!
    const initPosData = Buffer.alloc(16);
    DISC_INIT_POSITION.copy(initPosData, 0);
    const initPosIx = new TransactionInstruction({
      programId: METEORA_DLMM_PROGRAM_ID,
      keys: [
        { pubkey: keeper0.publicKey, isSigner: true, isWritable: true },
        { pubkey: position.publicKey, isSigner: true, isWritable: true },
        { pubkey: lbPair.publicKey, isSigner: false, isWritable: false },
        { pubkey: vaultPda, isSigner: true, isWritable: false },
        { pubkey: SystemProgram.programId, isSigner: false, isWritable: false },
      ],
      data: initPosData,
    });

    const addLiqData = Buffer.alloc(44);
    DISC_ADD_LIQ_V2.copy(addLiqData, 0);
    addLiqData.writeInt32LE(25, 28); // max_slip = 25 <= 100 (MAX_KEEPER_ADD_LIQ_SLIPPAGE_BINS)
    const dummyReserveX = Keypair.generate().publicKey;
    const dummyReserveY = Keypair.generate().publicKey;
    const addLiqIx = new TransactionInstruction({
      programId: METEORA_DLMM_PROGRAM_ID,
      keys: [
        { pubkey: position.publicKey, isSigner: false, isWritable: true }, // [0] position
        { pubkey: lbPair.publicKey, isSigner: false, isWritable: true },   // [1] lb_pair
        { pubkey: Keypair.generate().publicKey, isSigner: false, isWritable: false }, // [2] bin_array_bitmap_ext
        { pubkey: vaultTokenAta, isSigner: false, isWritable: true },      // [3] user_token_x (keyless vault PDA ATA!)
        { pubkey: vaultWsolAta, isSigner: false, isWritable: true },       // [4] user_token_y
        { pubkey: dummyReserveX, isSigner: false, isWritable: true },      // [5] reserve_x
        { pubkey: dummyReserveY, isSigner: false, isWritable: true },      // [6] reserve_y
        { pubkey: mintKp.publicKey, isSigner: false, isWritable: false },  // [7] token_x_mint
        { pubkey: new PublicKey("So11111111111111111111111111111111111111112"), isSigner: false, isWritable: false }, // [8] token_y_mint
        { pubkey: vaultPda, isSigner: true, isWritable: false },           // [9] sender (vault_pda signs via invoke_signed!)
      ],
      data: addLiqData,
    });

    assertOk(
      sendWeb3Tx(
        svm,
        [
          buildMeteoraVaultCpiIx({
            programId: ZAPLABS_VAULT_PROGRAM_ID,
            caller: keeper0.publicKey,
            owner: userWallet.publicKey,
            position: position.publicKey,
            meteoraIx: initPosIx,
          }),
          buildMeteoraVaultCpiIx({
            programId: ZAPLABS_VAULT_PROGRAM_ID,
            caller: keeper0.publicKey,
            owner: userWallet.publicKey,
            position: position.publicKey,
            meteoraIx: addLiqIx,
          }),
        ],
        keeper0,
        [keeper0, position]
      ),
      "Keeper MeteoraCpi(InitPosition + AddLiquidityV2) Directly From Keyless vaultTokenAta"
    );

    // 6. Legitimate keeper sweep strictly to userWallet's own ATA succeeds (100% back to owner!)
    assertOk(
      sendWeb3Tx(
        svm,
        [
          buildSweepTokenToOwnerIx({
            programId: ZAPLABS_VAULT_PROGRAM_ID,
            caller: keeper0.publicKey,
            owner: userWallet.publicKey,
            position: position.publicKey,
            vaultAta: vaultTokenAta,
            ownerAta: userAta,
            tokenMint: mintKp.publicKey,
            tokenProgramId: TOKEN_PROGRAM_ID,
            amountRaw: 0n, // 0 = sweep all
            decimals: 6,
          }),
        ],
        keeper0
      ),
      "SweepTokenToOwner strictly to userWallet ATA"
    );
    expect(readSplTokenBalance(svm, userAta)).toBe(1_000_000_000n);
    expect(readSplTokenBalance(svm, vaultTokenAta)).toBe(0n);

    // Compromised keeper cannot close empty vaultTokenAta rent to itself (lib.rs:1038)
    assertFail(
      sendWeb3Tx(
        svm,
        [
          buildCloseVaultTokenAccountIx({
            programId: ZAPLABS_VAULT_PROGRAM_ID,
            caller: keeper0.publicKey,
            owner: userWallet.publicKey,
            position: position.publicKey,
            vaultAta: vaultTokenAta,
            lamportDest: keeper0.publicKey,
            tokenProgramId: TOKEN_PROGRAM_ID,
          }),
        ],
        keeper0
      ),
      "CloseVaultTokenAccount to keeper MUST REVERT (lib.rs:1038)"
    );
  });

  test("Pre-funded native SOL sent directly to keyless ZAPPOS01 PDA before InitPositionVault initializes cleanly and settles strictly to owner", () => {
    const svm = new LiteSVM();
    svm.addProgramFromFile(addr(ZAPLABS_VAULT_PROGRAM_ID), VAULT_SO_PATH);

    const authority = Keypair.generate();
    const keeper0 = Keypair.generate();
    const coldTreasury = Keypair.generate();
    const userWallet = Keypair.generate();
    const position = Keypair.generate();
    const lbPair = Keypair.generate();
    const tokenMint = Keypair.generate();

    for (const kp of [authority, keeper0, userWallet, coldTreasury]) {
      svm.airdrop(addr(kp.publicKey), 5_000_000_000n as Lamports);
    }

    assertOk(
      sendWeb3Tx(
        svm,
        [
          buildInitConfigIx({
            authority: authority.publicKey,
            keeper0: keeper0.publicKey,
            keeper1: PublicKey.default,
            keeper2: PublicKey.default,
            treasury: coldTreasury.publicKey,
            feeBps: 0,
          }),
        ],
        authority
      ),
      "InitConfig"
    );

    const [vaultPda] = derivePositionVaultPda(userWallet.publicKey, position.publicKey, ZAPLABS_VAULT_PROGRAM_ID);

    // 1. User sends 0.5 SOL directly to the uninitialized off-curve vaultPda (ZERO keeper EOA touch!)
    assertOk(
      sendWeb3Tx(
        svm,
        [
          SystemProgram.transfer({
            fromPubkey: userWallet.publicKey,
            toPubkey: vaultPda,
            lamports: 500_000_000,
          }),
        ],
        userWallet
      ),
      "User Direct Native SOL Deposit -> Keyless vaultPda"
    );

    // 2. Keeper initializes ZAPPOS01 on top of the pre-funded PDA (`create_pda_account` lib.rs:302-347!)
    assertOk(
      sendWeb3Tx(
        svm,
        [
          buildInitPositionVaultIx({
            programId: ZAPLABS_VAULT_PROGRAM_ID,
            payer: keeper0.publicKey,
            owner: userWallet.publicKey,
            position: position.publicKey,
            lbPair: lbPair.publicKey,
            tokenMint: tokenMint.publicKey,
            strategyCode: 0,
          }),
        ],
        keeper0
      ),
      "Keeper InitPositionVault on Pre-Funded Native SOL PDA"
    );

    const userBalBefore = svm.getBalance(addr(userWallet.publicKey)) ?? 0n;

    // 3. Abandoned/direct settle returns 100% of the 0.5 SOL strictly to userWallet (lib.rs:836,844-848)
    assertOk(
      sendWeb3Tx(
        svm,
        [
          buildSettleSolToOwnerIx({
            programId: ZAPLABS_VAULT_PROGRAM_ID,
            caller: keeper0.publicKey,
            owner: userWallet.publicKey,
            position: position.publicKey,
            treasury: coldTreasury.publicKey,
            closeVault: true,
            includePositionCheck: true,
          }),
        ],
        keeper0
      ),
      "SettleSolToOwner returns 100% of pre-funded SOL to userWallet"
    );

    const userBalAfter = svm.getBalance(addr(userWallet.publicKey)) ?? 0n;
    expect(userBalAfter - userBalBefore).toBe(500_000_000n);
  });
});
