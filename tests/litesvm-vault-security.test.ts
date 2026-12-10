/**
 * Round-4 Permanent Regression & Real Compiled BPF `.so` LiteSVM Torture Suite
 *
 * Part 1: Real SBF bytecode execution of compiled mainnet `program/target/deploy/pump_zap_vault.so`
 *         against `tests/fixtures/mock_meteora.so` + built-in SPL Token & System programs in LiteSVM.
 * Part 2: Permanent regression guards for all 6 Round-4 differential findings (`R4-HIGH-1..3`, `R4-MED-1..3`).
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
  createSyncNativeInstruction,
  getAssociatedTokenAddressSync,
} from "@solana/spl-token";

import {
  METEORA_DLMM_PROGRAM_ID,
  POS_VAULT_SIZE,
  STATUS_CLOSED,
  STATUS_OPEN,
  WSOL_MINT,
  ZAPLABS_VAULT_PROGRAM_ID,
  buildCloseVaultTokenAccountIx,
  buildInitPositionVaultIx,
  buildMeteoraVaultCpiIx,
  buildSetVaultLockIx,
  buildSettleSolToOwnerIx,
  buildSweepTokenToOwnerIx,
  decodePositionVault,
  deriveConfigPda,
  derivePositionVaultPda,
  translateMeteoraInstructionsForOwnerVault,
} from "../packages/pro/src/vault";

const ROOT = resolve(import.meta.dir, "..");
const VAULT_SO_PATH = join(ROOT, "tests/fixtures/pump_zap_vault.so");
const MOCK_METEORA_SO_PATH = join(ROOT, "tests/fixtures/mock_meteora.so");

const DISC_ADD_LIQ_V2 = Buffer.from([3, 221, 149, 218, 111, 141, 118, 213]);
const DISC_CLOSE_POS_V2 = Buffer.from([174, 90, 35, 115, 186, 40, 147, 226]);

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
    throw new Error(`${label} unexpectedly FAILED: ${res.toString()}\nLogs:\n${res.meta().logs().join("\n")}`);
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

function buildMockAddLiqV2MeteoraIx(params: {
  position: PublicKey;
  lbPair: PublicKey;
  tokenMint: PublicKey;
  vaultPda: PublicKey;
  maxActiveBinSlippage: number;
}): TransactionInstruction {
  const data = Buffer.alloc(48);
  DISC_ADD_LIQ_V2.copy(data, 0);
  data.writeInt32LE(params.maxActiveBinSlippage, 28);
  const dummy = Keypair.generate().publicKey;
  return new TransactionInstruction({
    programId: METEORA_DLMM_PROGRAM_ID,
    keys: [
      { pubkey: params.position, isSigner: false, isWritable: true },
      { pubkey: params.lbPair, isSigner: false, isWritable: true },
      { pubkey: dummy, isSigner: false, isWritable: false },
      { pubkey: dummy, isSigner: false, isWritable: true },
      { pubkey: dummy, isSigner: false, isWritable: true },
      { pubkey: dummy, isSigner: false, isWritable: true },
      { pubkey: dummy, isSigner: false, isWritable: true },
      { pubkey: params.tokenMint, isSigner: false, isWritable: false },
      { pubkey: WSOL_MINT, isSigner: false, isWritable: false },
      { pubkey: params.vaultPda, isSigner: true, isWritable: false },
    ],
    data,
  });
}

function buildMockClosePosV2MeteoraIx(params: {
  position: PublicKey;
  vaultPda: PublicKey;
  rentReceiver: PublicKey;
}): TransactionInstruction {
  return new TransactionInstruction({
    programId: METEORA_DLMM_PROGRAM_ID,
    keys: [
      { pubkey: params.position, isSigner: false, isWritable: true },
      { pubkey: params.vaultPda, isSigner: true, isWritable: false },
      { pubkey: params.rentReceiver, isSigner: false, isWritable: true },
    ],
    data: DISC_CLOSE_POS_V2,
  });
}

describe("ZapLabs Immutable Pinocchio v1.2 Vault — Compiled BPF LiteSVM Security Suite", () => {
  const hasCompiledSo = existsSync(VAULT_SO_PATH) && existsSync(MOCK_METEORA_SO_PATH);

  test.skipIf(!hasCompiledSo)(
    "Full Sovereign Pro + Keeper Lifecycle & 11 Adversarial Account-Aliasing Exploits in Real BPF",
    () => {
      const svm = new LiteSVM().withDefaultPrograms().withNativeMints();
      svm.addProgramFromFile(addr(ZAPLABS_VAULT_PROGRAM_ID), VAULT_SO_PATH);
      svm.addProgramFromFile(addr(METEORA_DLMM_PROGRAM_ID), MOCK_METEORA_SO_PATH);

      const authority = Keypair.generate();
      const keeper0 = Keypair.generate();
      const keeper1 = Keypair.generate();
      const keeper2 = Keypair.generate();
      const treasury = Keypair.generate();
      const owner = Keypair.generate();
      const attacker = Keypair.generate();
      const mintKp = Keypair.generate();
      const positionKp = Keypair.generate();
      const lbPair = Keypair.generate().publicKey;

      for (const kp of [authority, keeper0, keeper1, keeper2, treasury, owner, attacker]) {
        svm.airdrop(addr(kp.publicKey), 20_000_000_000n as Lamports);
      }

      // Fee cap > 200 bps rejected in BPF
      assertFail(
        sendWeb3Tx(
          svm,
          [
            buildInitConfigIx({
              authority: authority.publicKey,
              keeper0: keeper0.publicKey,
              keeper1: keeper1.publicKey,
              keeper2: keeper2.publicKey,
              treasury: treasury.publicKey,
              feeBps: 201,
            }),
          ],
          authority
        ),
        "InitConfig(fee_bps=201)"
      );

      // InitConfig(100 bps = 1%)
      assertOk(
        sendWeb3Tx(
          svm,
          [
            buildInitConfigIx({
              authority: authority.publicKey,
              keeper0: keeper0.publicKey,
              keeper1: keeper1.publicKey,
              keeper2: keeper2.publicKey,
              treasury: treasury.publicKey,
              feeBps: 100,
            }),
          ],
          authority
        ),
        "InitConfig(100 bps)"
      );

      const mintRent = Number(svm.minimumBalanceForRentExemption(BigInt(MINT_SIZE)));
      assertOk(
        sendWeb3Tx(
          svm,
          [
            SystemProgram.createAccount({
              fromPubkey: authority.publicKey,
              newAccountPubkey: mintKp.publicKey,
              lamports: mintRent,
              space: MINT_SIZE,
              programId: TOKEN_PROGRAM_ID,
            }),
            createInitializeMintInstruction(mintKp.publicKey, 6, authority.publicKey, null, TOKEN_PROGRAM_ID),
          ],
          authority,
          [authority, mintKp]
        ),
        "Create SPL mint"
      );

      svm.setAccount({
        address: addr(positionKp.publicKey),
        data: new Uint8Array(128),
        executable: false,
        lamports: 57_000_000n as Lamports,
        programAddress: addr(METEORA_DLMM_PROGRAM_ID),
        space: 128n,
      });

      const [vaultPda] = derivePositionVaultPda(owner.publicKey, positionKp.publicKey);

      // Stranger InitPositionVault rejected
      assertFail(
        sendWeb3Tx(
          svm,
          [
            buildInitPositionVaultIx({
              payer: attacker.publicKey,
              owner: owner.publicKey,
              position: positionKp.publicKey,
              lbPair,
              tokenMint: mintKp.publicKey,
              strategyCode: 3,
            }),
          ],
          attacker
        ),
        "Stranger InitPositionVault"
      );

      // Keeper opens PositionVault
      assertOk(
        sendWeb3Tx(
          svm,
          [
            buildInitPositionVaultIx({
              payer: keeper0.publicKey,
              owner: owner.publicKey,
              position: positionKp.publicKey,
              lbPair,
              tokenMint: mintKp.publicKey,
              strategyCode: 3,
            }),
          ],
          keeper0
        ),
        "Keeper InitPositionVault"
      );

      const vaultTokenAta = getAssociatedTokenAddressSync(mintKp.publicKey, vaultPda, true, TOKEN_PROGRAM_ID);
      const ownerTokenAta = getAssociatedTokenAddressSync(mintKp.publicKey, owner.publicKey, true, TOKEN_PROGRAM_ID);
      const attackerTokenAta = getAssociatedTokenAddressSync(mintKp.publicKey, attacker.publicKey, true, TOKEN_PROGRAM_ID);
      const vaultWsolAta = getAssociatedTokenAddressSync(WSOL_MINT, vaultPda, true, TOKEN_PROGRAM_ID);

      assertOk(
        sendWeb3Tx(
          svm,
          [
            createAssociatedTokenAccountIdempotentInstruction(authority.publicKey, vaultTokenAta, vaultPda, mintKp.publicKey),
            createAssociatedTokenAccountIdempotentInstruction(authority.publicKey, ownerTokenAta, owner.publicKey, mintKp.publicKey),
            createAssociatedTokenAccountIdempotentInstruction(authority.publicKey, attackerTokenAta, attacker.publicKey, mintKp.publicKey),
            createAssociatedTokenAccountIdempotentInstruction(authority.publicKey, vaultWsolAta, vaultPda, WSOL_MINT),
            createMintToInstruction(mintKp.publicKey, vaultTokenAta, authority.publicKey, 10_000_000n),
            SystemProgram.transfer({ fromPubkey: authority.publicKey, toPubkey: vaultPda, lamports: 1_000_000_000n }),
          ],
          authority
        ),
        "Fund vault & ATAs"
      );

      // Keeper MeteoraCpi + partial SettleSolToOwner (exact 1% fee) + SweepToken + CloseVaultTokenAccount
      assertOk(
        sendWeb3Tx(
          svm,
          [
            buildMeteoraVaultCpiIx({
              caller: keeper0.publicKey,
              owner: owner.publicKey,
              position: positionKp.publicKey,
              meteoraIx: buildMockAddLiqV2MeteoraIx({
                position: positionKp.publicKey,
                lbPair,
                tokenMint: mintKp.publicKey,
                vaultPda,
                maxActiveBinSlippage: 20,
              }),
            }),
          ],
          keeper0
        ),
        "Keeper MeteoraCpi"
      );

      const ownerSolBefore = BigInt(svm.getBalance(addr(owner.publicKey)) ?? 0n);
      const treasurySolBefore = BigInt(svm.getBalance(addr(treasury.publicKey)) ?? 0n);
      assertOk(
        sendWeb3Tx(
          svm,
          [
            buildSettleSolToOwnerIx({
              caller: keeper0.publicKey,
              owner: owner.publicKey,
              position: positionKp.publicKey,
              treasury: treasury.publicKey,
              closeVault: false,
            }),
          ],
          keeper0
        ),
        "Keeper SettleSolToOwner (1% fee)"
      );
      expect(BigInt(svm.getBalance(addr(owner.publicKey)) ?? 0n) - ownerSolBefore).toBe(990_000_000n);
      expect(BigInt(svm.getBalance(addr(treasury.publicKey)) ?? 0n) - treasurySolBefore).toBe(10_000_000n);

      assertOk(
        sendWeb3Tx(
          svm,
          [
            buildSweepTokenToOwnerIx({
              caller: keeper0.publicKey,
              owner: owner.publicKey,
              position: positionKp.publicKey,
              vaultAta: vaultTokenAta,
              ownerAta: ownerTokenAta,
              tokenMint: mintKp.publicKey,
              tokenProgramId: TOKEN_PROGRAM_ID,
              decimals: 6,
              amountRaw: 3_000_000n,
            }),
            buildCloseVaultTokenAccountIx({
              caller: keeper0.publicKey,
              owner: owner.publicKey,
              position: positionKp.publicKey,
              vaultAta: vaultWsolAta,
              lamportDest: vaultPda,
              tokenProgramId: TOKEN_PROGRAM_ID,
            }),
          ],
          keeper0
        ),
        "Keeper Sweep + CloseWsol"
      );

      // Re-fund vault & lock via owner SetVaultLock(1)
      assertOk(
        sendWeb3Tx(
          svm,
          [
            createAssociatedTokenAccountIdempotentInstruction(authority.publicKey, vaultWsolAta, vaultPda, WSOL_MINT),
            SystemProgram.transfer({ fromPubkey: authority.publicKey, toPubkey: vaultPda, lamports: 1_000_000_000n }),
          ],
          authority
        ),
        "Re-fund vault"
      );

      // Non-owner SetVaultLock rejected
      assertFail(
        sendWeb3Tx(
          svm,
          [
            new TransactionInstruction({
              programId: ZAPLABS_VAULT_PROGRAM_ID,
              keys: [
                { pubkey: keeper0.publicKey, isSigner: true, isWritable: false },
                { pubkey: vaultPda, isSigner: false, isWritable: true },
              ],
              data: Buffer.from([7, 1]),
            }),
          ],
          keeper0
        ),
        "Keeper SetVaultLock(1)"
      );

      // Non-signer owner SetVaultLock rejected
      assertFail(
        sendWeb3Tx(
          svm,
          [
            new TransactionInstruction({
              programId: ZAPLABS_VAULT_PROGRAM_ID,
              keys: [
                { pubkey: owner.publicKey, isSigner: false, isWritable: false },
                { pubkey: vaultPda, isSigner: false, isWritable: true },
              ],
              data: Buffer.from([7, 1]),
            }),
          ],
          attacker
        ),
        "Non-signer owner SetVaultLock(1)"
      );

      assertOk(
        sendWeb3Tx(
          svm,
          [buildSetVaultLockIx({ owner: owner.publicKey, position: positionKp.publicKey, locked: true })],
          owner
        ),
        "Owner SetVaultLock(1)"
      );

      // All 4 keeper instructions blocked while vd[139] == 1
      assertFail(
        sendWeb3Tx(
          svm,
          [
            buildMeteoraVaultCpiIx({
              caller: keeper0.publicKey,
              owner: owner.publicKey,
              position: positionKp.publicKey,
              meteoraIx: buildMockAddLiqV2MeteoraIx({
                position: positionKp.publicKey,
                lbPair,
                tokenMint: mintKp.publicKey,
                vaultPda,
                maxActiveBinSlippage: 10,
              }),
            }),
          ],
          keeper0
        ),
        "Locked: keeper Ix 3"
      );
      assertFail(
        sendWeb3Tx(
          svm,
          [
            buildSettleSolToOwnerIx({
              caller: keeper0.publicKey,
              owner: owner.publicKey,
              position: positionKp.publicKey,
              treasury: treasury.publicKey,
              closeVault: false,
            }),
          ],
          keeper0
        ),
        "Locked: keeper Ix 4"
      );
      assertFail(
        sendWeb3Tx(
          svm,
          [
            buildSweepTokenToOwnerIx({
              caller: keeper0.publicKey,
              owner: owner.publicKey,
              position: positionKp.publicKey,
              vaultAta: vaultTokenAta,
              ownerAta: ownerTokenAta,
              tokenMint: mintKp.publicKey,
              tokenProgramId: TOKEN_PROGRAM_ID,
              decimals: 6,
              amountRaw: 1_000_000n,
            }),
          ],
          keeper0
        ),
        "Locked: keeper Ix 5"
      );
      assertFail(
        sendWeb3Tx(
          svm,
          [
            buildCloseVaultTokenAccountIx({
              caller: keeper0.publicKey,
              owner: owner.publicKey,
              position: positionKp.publicKey,
              vaultAta: vaultWsolAta,
              lamportDest: vaultPda,
              tokenProgramId: TOKEN_PROGRAM_ID,
            }),
          ],
          keeper0
        ),
        "Locked: keeper Ix 6"
      );

      // Owner self-execution while locked: 0% protocol fee even with Config.fee_bps = 100!
      const treasuryBeforeOwner = BigInt(svm.getBalance(addr(treasury.publicKey)) ?? 0n);
      const ownerBeforeOwner = BigInt(svm.getBalance(addr(owner.publicKey)) ?? 0n);
      const vaultBeforeOwner = BigInt(svm.getBalance(addr(vaultPda)) ?? 0n);
      const minVaultRent = BigInt(svm.minimumBalanceForRentExemption(BigInt(POS_VAULT_SIZE)));

      assertOk(
        sendWeb3Tx(
          svm,
          [
            buildMeteoraVaultCpiIx({
              caller: owner.publicKey,
              owner: owner.publicKey,
              position: positionKp.publicKey,
              meteoraIx: buildMockAddLiqV2MeteoraIx({
                position: positionKp.publicKey,
                lbPair,
                tokenMint: mintKp.publicKey,
                vaultPda,
                maxActiveBinSlippage: 150,
              }),
            }),
            buildSettleSolToOwnerIx({
              caller: owner.publicKey,
              owner: owner.publicKey,
              position: positionKp.publicKey,
              treasury: treasury.publicKey,
              closeVault: false,
            }),
            buildSweepTokenToOwnerIx({
              caller: owner.publicKey,
              owner: owner.publicKey,
              position: positionKp.publicKey,
              vaultAta: vaultTokenAta,
              ownerAta: ownerTokenAta,
              tokenMint: mintKp.publicKey,
              tokenProgramId: TOKEN_PROGRAM_ID,
              decimals: 6,
              amountRaw: 2_000_000n,
            }),
            buildCloseVaultTokenAccountIx({
              caller: owner.publicKey,
              owner: owner.publicKey,
              position: positionKp.publicKey,
              vaultAta: vaultWsolAta,
              lamportDest: owner.publicKey,
              tokenProgramId: TOKEN_PROGRAM_ID,
            }),
          ],
          owner
        ),
        "Owner self-exec Ix 3+4+5+6 while locked"
      );
      expect(BigInt(svm.getBalance(addr(treasury.publicKey)) ?? 0n) - treasuryBeforeOwner).toBe(0n);
      expect(BigInt(svm.getBalance(addr(owner.publicKey)) ?? 0n)).toBeGreaterThan(
        ownerBeforeOwner + (vaultBeforeOwner - minVaultRent) - 5_000n
      );

      // Unlock + adversarial account-aliasing checks
      assertOk(
        sendWeb3Tx(
          svm,
          [buildSetVaultLockIx({ owner: owner.publicKey, position: positionKp.publicKey, locked: false })],
          owner
        ),
        "Owner SetVaultLock(0)"
      );

      // Spoofed owner_dest, spoofed treasury, wrong lb_pair, wrong position, uninit vault, keeper max_slip=101,
      // spoofed rent_receiver, spoofed sweep ATA, spoofed close dest
      assertFail(
        sendWeb3Tx(
          svm,
          [
            new TransactionInstruction({
              programId: ZAPLABS_VAULT_PROGRAM_ID,
              keys: [
                { pubkey: keeper0.publicKey, isSigner: true, isWritable: false },
                { pubkey: deriveConfigPda()[0], isSigner: false, isWritable: false },
                { pubkey: vaultPda, isSigner: false, isWritable: true },
                { pubkey: attacker.publicKey, isSigner: false, isWritable: true },
                { pubkey: treasury.publicKey, isSigner: false, isWritable: true },
              ],
              data: Buffer.from([4, 0]),
            }),
          ],
          keeper0
        ),
        "Spoofed owner_dest"
      );
      assertFail(
        sendWeb3Tx(
          svm,
          [
            buildSettleSolToOwnerIx({
              caller: keeper0.publicKey,
              owner: owner.publicKey,
              position: positionKp.publicKey,
              treasury: attacker.publicKey,
              closeVault: false,
            }),
          ],
          keeper0
        ),
        "Spoofed treasury"
      );
      assertFail(
        sendWeb3Tx(
          svm,
          [
            buildMeteoraVaultCpiIx({
              caller: keeper0.publicKey,
              owner: owner.publicKey,
              position: positionKp.publicKey,
              meteoraIx: buildMockAddLiqV2MeteoraIx({
                position: positionKp.publicKey,
                lbPair: Keypair.generate().publicKey,
                tokenMint: mintKp.publicKey,
                vaultPda,
                maxActiveBinSlippage: 10,
              }),
            }),
          ],
          keeper0
        ),
        "Wrong lb_pair"
      );
      assertFail(
        sendWeb3Tx(
          svm,
          [
            buildMeteoraVaultCpiIx({
              caller: keeper0.publicKey,
              owner: owner.publicKey,
              position: positionKp.publicKey,
              meteoraIx: buildMockAddLiqV2MeteoraIx({
                position: Keypair.generate().publicKey,
                lbPair,
                tokenMint: mintKp.publicKey,
                vaultPda,
                maxActiveBinSlippage: 10,
              }),
            }),
          ],
          keeper0
        ),
        "Wrong position"
      );
      const fakePos = Keypair.generate().publicKey;
      const [uninitVaultPda] = derivePositionVaultPda(owner.publicKey, fakePos);
      assertFail(
        sendWeb3Tx(
          svm,
          [
            buildMeteoraVaultCpiIx({
              caller: keeper0.publicKey,
              owner: owner.publicKey,
              position: fakePos,
              meteoraIx: buildMockAddLiqV2MeteoraIx({
                position: fakePos,
                lbPair,
                tokenMint: mintKp.publicKey,
                vaultPda: uninitVaultPda,
                maxActiveBinSlippage: 10,
              }),
            }),
          ],
          keeper0
        ),
        "Uninitialized vault_pda"
      );
      assertFail(
        sendWeb3Tx(
          svm,
          [
            buildMeteoraVaultCpiIx({
              caller: keeper0.publicKey,
              owner: owner.publicKey,
              position: positionKp.publicKey,
              meteoraIx: buildMockAddLiqV2MeteoraIx({
                position: positionKp.publicKey,
                lbPair,
                tokenMint: mintKp.publicKey,
                vaultPda,
                maxActiveBinSlippage: 101,
              }),
            }),
          ],
          keeper0
        ),
        "Keeper max_slip=101"
      );
      assertFail(
        sendWeb3Tx(
          svm,
          [
            buildMeteoraVaultCpiIx({
              caller: keeper0.publicKey,
              owner: owner.publicKey,
              position: positionKp.publicKey,
              meteoraIx: buildMockClosePosV2MeteoraIx({
                position: positionKp.publicKey,
                vaultPda,
                rentReceiver: attacker.publicKey,
              }),
            }),
          ],
          keeper0
        ),
        "Spoofed rent_receiver"
      );
      assertFail(
        sendWeb3Tx(
          svm,
          [
            buildSweepTokenToOwnerIx({
              caller: keeper0.publicKey,
              owner: owner.publicKey,
              position: positionKp.publicKey,
              vaultAta: vaultTokenAta,
              ownerAta: attackerTokenAta,
              tokenMint: mintKp.publicKey,
              tokenProgramId: TOKEN_PROGRAM_ID,
              decimals: 6,
              amountRaw: 1_000_000n,
            }),
          ],
          keeper0
        ),
        "Spoofed sweep ATA"
      );
      assertFail(
        sendWeb3Tx(
          svm,
          [
            buildCloseVaultTokenAccountIx({
              caller: keeper0.publicKey,
              owner: owner.publicKey,
              position: positionKp.publicKey,
              vaultAta: vaultTokenAta,
              lamportDest: attacker.publicKey,
              tokenProgramId: TOKEN_PROGRAM_ID,
            }),
          ],
          keeper0
        ),
        "Spoofed close dest"
      );

      // Final close: close_position2 -> vd[138]=STATUS_CLOSED -> SettleSolToOwner(closeVault=1) drains vault to 0
      assertOk(
        sendWeb3Tx(
          svm,
          [
            buildMeteoraVaultCpiIx({
              caller: owner.publicKey,
              owner: owner.publicKey,
              position: positionKp.publicKey,
              meteoraIx: buildMockClosePosV2MeteoraIx({
                position: positionKp.publicKey,
                vaultPda,
                rentReceiver: vaultPda,
              }),
            }),
          ],
          owner
        ),
        "Owner close_position2"
      );
      const afterClosePos = svm.getAccount(addr(vaultPda));
      expect(afterClosePos.exists && decodePositionVault(afterClosePos.data)?.status).toBe(STATUS_CLOSED);

      assertOk(
        sendWeb3Tx(
          svm,
          [
            buildSweepTokenToOwnerIx({
              caller: owner.publicKey,
              owner: owner.publicKey,
              position: positionKp.publicKey,
              vaultAta: vaultTokenAta,
              ownerAta: ownerTokenAta,
              tokenMint: mintKp.publicKey,
              tokenProgramId: TOKEN_PROGRAM_ID,
              decimals: 6,
              amountRaw: 0n,
            }),
            buildCloseVaultTokenAccountIx({
              caller: owner.publicKey,
              owner: owner.publicKey,
              position: positionKp.publicKey,
              vaultAta: vaultTokenAta,
              lamportDest: owner.publicKey,
              tokenProgramId: TOKEN_PROGRAM_ID,
            }),
            buildSettleSolToOwnerIx({
              caller: owner.publicKey,
              owner: owner.publicKey,
              position: positionKp.publicKey,
              treasury: treasury.publicKey,
              closeVault: true,
            }),
          ],
          owner
        ),
        "Owner final sweep + close vault"
      );
      expect(BigInt(svm.getBalance(addr(vaultPda)) ?? 0n)).toBe(0n);
      const finalTok = svm.getAccount(addr(ownerTokenAta));
      expect(finalTok.exists).toBe(true);
      expect(Buffer.from(finalTok.exists ? finalTok.data : []).readBigUInt64LE(64)).toBe(10_000_000n);
    }
  );

  test.skipIf(!hasCompiledSo)(
    "Flow B Owner Direct Open + Premature Close Guard + Duplicate Mutable Aliasing + Abandoned Vault Recovery",
    () => {
      const svm = new LiteSVM().withDefaultPrograms().withNativeMints();
      svm.addProgramFromFile(addr(ZAPLABS_VAULT_PROGRAM_ID), VAULT_SO_PATH);
      svm.addProgramFromFile(addr(METEORA_DLMM_PROGRAM_ID), MOCK_METEORA_SO_PATH);

      const authority = Keypair.generate();
      const keeper0 = Keypair.generate();
      const treasury = Keypair.generate();
      const owner = Keypair.generate();
      const posLive = Keypair.generate();
      const posAbandoned = Keypair.generate();
      const lbPair = Keypair.generate().publicKey;
      const tokenMint = Keypair.generate().publicKey;

      for (const kp of [authority, keeper0, treasury, owner]) {
        svm.airdrop(addr(kp.publicKey), 10_000_000_000n as Lamports);
      }

      assertOk(
        sendWeb3Tx(
          svm,
          [
            buildInitConfigIx({
              authority: authority.publicKey,
              keeper0: keeper0.publicKey,
              keeper1: keeper0.publicKey,
              keeper2: keeper0.publicKey,
              treasury: treasury.publicKey,
              feeBps: 200,
            }),
          ],
          authority
        ),
        "InitConfig(200 bps)"
      );

      svm.setAccount({
        address: addr(posLive.publicKey),
        data: new Uint8Array(64),
        executable: false,
        lamports: 57_000_000n as Lamports,
        programAddress: addr(METEORA_DLMM_PROGRAM_ID),
        space: 64n,
      });

      const [liveVaultPda] = derivePositionVaultPda(owner.publicKey, posLive.publicKey);
      assertOk(
        sendWeb3Tx(
          svm,
          [
            buildInitPositionVaultIx({
              payer: owner.publicKey,
              owner: owner.publicKey,
              position: posLive.publicKey,
              lbPair,
              tokenMint,
              strategyCode: 3,
            }),
            buildSetVaultLockIx({ owner: owner.publicKey, position: posLive.publicKey, locked: true }),
            SystemProgram.transfer({ fromPubkey: owner.publicKey, toPubkey: liveVaultPda, lamports: 500_000_000n }),
          ],
          owner
        ),
        "Flow B Direct Open + Lock"
      );

      const treasuryBefore = BigInt(svm.getBalance(addr(treasury.publicKey)) ?? 0n);
      assertOk(
        sendWeb3Tx(
          svm,
          [
            buildSettleSolToOwnerIx({
              owner: owner.publicKey,
              position: posLive.publicKey,
              treasury: treasury.publicKey,
              closeVault: true,
              includePositionCheck: true,
            }),
          ],
          owner
        ),
        "Premature closeVault=1 while PositionV2 live"
      );
      const livePost = svm.getAccount(addr(liveVaultPda));
      expect(livePost.exists && decodePositionVault(livePost.data)?.status).toBe(STATUS_OPEN);
      expect(BigInt(svm.getBalance(addr(treasury.publicKey)) ?? 0n)).toBe(treasuryBefore);

      // Duplicate mutable aliasing (vault_pda == owner_dest) rejected
      assertFail(
        sendWeb3Tx(
          svm,
          [
            new TransactionInstruction({
              programId: ZAPLABS_VAULT_PROGRAM_ID,
              keys: [
                { pubkey: owner.publicKey, isSigner: true, isWritable: false },
                { pubkey: deriveConfigPda()[0], isSigner: false, isWritable: false },
                { pubkey: liveVaultPda, isSigner: false, isWritable: true },
                { pubkey: liveVaultPda, isSigner: false, isWritable: true },
                { pubkey: treasury.publicKey, isSigner: false, isWritable: true },
              ],
              data: Buffer.from([4, 0]),
            }),
          ],
          owner
        ),
        "Duplicate mutable vault_pda == owner_dest"
      );

      // Abandoned Flow B vault recovery (PositionV2 absent -> 0 lamports, 0 bytes)
      const [abandonedVaultPda] = derivePositionVaultPda(owner.publicKey, posAbandoned.publicKey);
      assertOk(
        sendWeb3Tx(
          svm,
          [
            buildInitPositionVaultIx({
              payer: owner.publicKey,
              owner: owner.publicKey,
              position: posAbandoned.publicKey,
              lbPair,
              tokenMint,
              strategyCode: 3,
            }),
            buildSetVaultLockIx({ owner: owner.publicKey, position: posAbandoned.publicKey, locked: true }),
            SystemProgram.transfer({ fromPubkey: owner.publicKey, toPubkey: abandonedVaultPda, lamports: 250_000_000n }),
          ],
          owner
        ),
        "Create abandoned Flow B vault"
      );
      assertOk(
        sendWeb3Tx(
          svm,
          [
            buildSettleSolToOwnerIx({
              owner: owner.publicKey,
              position: posAbandoned.publicKey,
              treasury: treasury.publicKey,
              closeVault: true,
              includePositionCheck: true,
            }),
          ],
          owner
        ),
        "Recover abandoned Flow B vault"
      );
      expect(BigInt(svm.getBalance(addr(abandonedVaultPda)) ?? 0n)).toBe(0n);
      expect(BigInt(svm.getBalance(addr(treasury.publicKey)) ?? 0n)).toBe(treasuryBefore);
    }
  );
});
