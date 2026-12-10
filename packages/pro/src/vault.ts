/**
 * Standalone Pinocchio v1.2 Vault Instruction Builders & Account Decoders.
 * Byte-exact parity with live immutable mainnet program `BFsp8HhY7QvnVm9kpCgvBeJ4VmGXhxCjzbehcq22NEws`.
 * Zero dependency on ZapLabs private server `.env` or SQLite DB.
 */
import {
  ComputeBudgetProgram,
  PublicKey,
  SystemProgram,
  TransactionInstruction,
} from "@solana/web3.js";
import {
  ASSOCIATED_TOKEN_PROGRAM_ID,
  TOKEN_2022_PROGRAM_ID,
  TOKEN_PROGRAM_ID,
  getAssociatedTokenAddressSync,
} from "@solana/spl-token";

export const ZAPLABS_VAULT_PROGRAM_ID = new PublicKey(
  "BFsp8HhY7QvnVm9kpCgvBeJ4VmGXhxCjzbehcq22NEws"
);
/** Public mainnet ZapLabs Protocol Address Lookup Table (saves ~180-260B on v0 open/requote txs). */
export const ZAPLABS_PROTOCOL_ALT = new PublicKey(
  "2R3bVDe2Shphq6xsf7KVokFrLqmyCkmiNjeUP3FZUaKM"
);
export const METEORA_DLMM_PROGRAM_ID = new PublicKey(
  "LBUZKhRxPF3XUpBCjp4YzTKgLccjZhTSDM9YuVaPwxo"
);
export const WSOL_MINT = new PublicKey("So11111111111111111111111111111111111111112");

export const POS_VAULT_DISC = Buffer.from("ZAPPOS01", "ascii");
export const CFG_DISC = Buffer.from("ZAPCFG01", "ascii");
export const POS_VAULT_SIZE = 144;
export const CFG_SIZE = 176;
export const STATUS_OPEN = 1;
export const STATUS_CLOSED = 2;
export const MAX_SINGLE_POSITION_BINS = 69;
export const MAX_BIN_SLIPPAGE_ALLOWED = 100;

export const WHITELISTED_METEORA_DISCS = new Set<string>([
  "219,192,234,71,190,191,102,80", // initialize_position
  "46,82,125,146,85,141,228,153", // initialize_position_pda
  "7,3,150,127,148,40,61,200", // add_liquidity_by_strategy
  "3,221,149,218,111,141,118,213", // add_liquidity_by_strategy2
  "169,32,79,137,136,232,70,137", // claim_fee
  "112,191,101,171,28,144,127,187", // claim_fee2
  "149,95,181,242,94,90,158,162", // claim_reward
  "190,3,127,119,178,87,157,183", // claim_reward2
  "26,82,102,152,240,74,105,26", // remove_liquidity_by_range
  "204,2,195,145,53,145,145,205", // remove_liquidity_by_range2
  "10,51,61,35,112,105,24,85", // remove_all_liquidity
  "123,134,81,0,49,68,98,98", // close_position
  "174,90,35,115,186,40,147,226", // close_position2
  "59,124,212,118,91,152,110,157", // close_position_if_empty
]);

const ALLOWED_SETUP_METEORA_DISCS = new Set<string>([
  "35,86,19,185,78,212,75,211", // initialize_bin_array
  "47,157,226,180,12,240,33,71", // initialize_bin_array_bitmap_extension
]);

export interface DecodedPositionVault {
  owner: PublicKey;
  position: PublicKey;
  lbPair: PublicKey;
  tokenMint: PublicKey;
  strategyCode: number;
  bump: number;
  status: number;
  ownerLocked: boolean;
}

export function deriveConfigPda(
  programId: PublicKey = ZAPLABS_VAULT_PROGRAM_ID
): [PublicKey, number] {
  return PublicKey.findProgramAddressSync([Buffer.from("cfg")], programId);
}

export function derivePositionVaultPda(
  owner: PublicKey,
  position: PublicKey,
  programId: PublicKey = ZAPLABS_VAULT_PROGRAM_ID
): [PublicKey, number] {
  return PublicKey.findProgramAddressSync(
    [Buffer.from("pos"), owner.toBuffer(), position.toBuffer()],
    programId
  );
}

export function decodePositionVault(data: Uint8Array): DecodedPositionVault | null {
  const buf = Buffer.from(data);
  if (buf.length < POS_VAULT_SIZE) return null;
  if (!buf.subarray(0, 8).equals(POS_VAULT_DISC)) return null;
  return {
    owner: new PublicKey(buf.subarray(8, 40)),
    position: new PublicKey(buf.subarray(40, 72)),
    lbPair: new PublicKey(buf.subarray(72, 104)),
    tokenMint: new PublicKey(buf.subarray(104, 136)),
    strategyCode: buf[136] ?? 0,
    bump: buf[137] ?? 0,
    status: buf[138] ?? STATUS_OPEN,
    ownerLocked: buf[139] === 1,
  };
}

export function decodeConfigTreasury(data: Uint8Array): PublicKey | null {
  const buf = Buffer.from(data);
  if (buf.length < CFG_SIZE) return null;
  if (!buf.subarray(0, 8).equals(CFG_DISC)) return null;
  return new PublicKey(buf.subarray(136, 168));
}

/**
 * Reads total liquidity shares across all 70 bins of a Meteora DLMM `PositionV2` account.
 * Layout (`repr(C)`, bytemuck): [0..8] Anchor disc, [8..40] lb_pair, [40..72] owner,
 * [72..1192] liquidity_shares ([u128; 70]). (R3-CRIT-2 FIX: exact byte offset 72, not 80!)
 */
export function readPositionV2TotalLiquidityShares(data: Uint8Array): bigint {
  const buf = Buffer.from(data.buffer, data.byteOffset, data.byteLength);
  if (buf.length < 72 + 70 * 16) return 0n;
  let total = 0n;
  for (let i = 0; i < 70; i++) {
    const off = 72 + i * 16;
    const lo = buf.readBigUInt64LE(off);
    const hi = buf.readBigUInt64LE(off + 8);
    total += (hi << 64n) | lo;
  }
  return total;
}

export function dedupeInstructions(ixs: TransactionInstruction[]): TransactionInstruction[] {
  const seen = new Set<string>();
  const out: TransactionInstruction[] = [];
  for (const ix of ixs) {
    const key = `${ix.programId.toBase58()}:${Buffer.from(ix.data).toString("hex")}:${ix.keys
      .map((k) => `${k.pubkey.toBase58()}${k.isSigner ? "S" : ""}${k.isWritable ? "W" : ""}`)
      .join(",")}`;
    if (seen.has(key)) continue;
    seen.add(key);
    out.push(ix);
  }
  return out;
}

export function isWhitelistedMeteoraVaultIx(ix: TransactionInstruction): boolean {
  if (!ix.programId.equals(METEORA_DLMM_PROGRAM_ID) || ix.data.length < 8) return false;
  return WHITELISTED_METEORA_DISCS.has(Array.from(ix.data.subarray(0, 8)).join(","));
}

/** Ix 2: InitPositionVault — directly callable by `payer === owner` (zero ZapLabs keeper required!) */
export function buildInitPositionVaultIx(params: {
  owner: PublicKey;
  position: PublicKey;
  lbPair: PublicKey;
  tokenMint: PublicKey;
  strategyCode?: number; // default 3 (MM)
  payer?: PublicKey;
  programId?: PublicKey;
}): TransactionInstruction {
  const programId = params.programId ?? ZAPLABS_VAULT_PROGRAM_ID;
  const payer = params.payer ?? params.owner;
  const [configPda] = deriveConfigPda(programId);
  const [vaultPda] = derivePositionVaultPda(params.owner, params.position, programId);

  const data = Buffer.alloc(1 + 1 + 32 * 4);
  data.writeUInt8(2, 0);
  data.writeUInt8(params.strategyCode ?? 3, 1);
  params.owner.toBuffer().copy(data, 2);
  params.position.toBuffer().copy(data, 34);
  params.lbPair.toBuffer().copy(data, 66);
  params.tokenMint.toBuffer().copy(data, 98);

  return new TransactionInstruction({
    programId,
    keys: [
      { pubkey: payer, isSigner: true, isWritable: true },
      { pubkey: configPda, isSigner: false, isWritable: false },
      { pubkey: vaultPda, isSigner: false, isWritable: true },
      { pubkey: SystemProgram.programId, isSigner: false, isWritable: false },
    ],
    data,
  });
}

/** Ix 3: MeteoraCpi — wraps a whitelisted Meteora DLMM ix so `vaultPda` signs via CPI */
export function buildMeteoraVaultCpiIx(params: {
  caller: PublicKey;
  owner: PublicKey;
  position: PublicKey;
  meteoraIx: TransactionInstruction;
  programId?: PublicKey;
}): TransactionInstruction {
  const programId = params.programId ?? ZAPLABS_VAULT_PROGRAM_ID;
  const [configPda] = deriveConfigPda(programId);
  const [vaultPda] = derivePositionVaultPda(params.owner, params.position, programId);
  const data = Buffer.concat([Buffer.from([3]), Buffer.from(params.meteoraIx.data)]);
  const callerNeedsWritable = params.meteoraIx.keys.some(
    (k) => k.pubkey.equals(params.caller) && k.isWritable
  );

  return new TransactionInstruction({
    programId,
    keys: [
      { pubkey: params.caller, isSigner: true, isWritable: callerNeedsWritable },
      { pubkey: configPda, isSigner: false, isWritable: false },
      { pubkey: vaultPda, isSigner: false, isWritable: true },
      { pubkey: params.meteoraIx.programId, isSigner: false, isWritable: false },
      ...params.meteoraIx.keys.map((k) => ({
        pubkey: k.pubkey,
        isSigner: k.pubkey.equals(vaultPda) ? false : k.isSigner,
        isWritable: k.isWritable,
      })),
    ],
    data,
  });
}

/** Ix 4: SettleSolToOwner — `0%` protocol fee automatically enforced on-chain when `caller === owner`! */
export function buildSettleSolToOwnerIx(params: {
  owner: PublicKey;
  position: PublicKey;
  treasury: PublicKey;
  closeVault: boolean;
  caller?: PublicKey;
  includePositionCheck?: boolean;
  programId?: PublicKey;
}): TransactionInstruction {
  const programId = params.programId ?? ZAPLABS_VAULT_PROGRAM_ID;
  const caller = params.caller ?? params.owner;
  const [configPda] = deriveConfigPda(programId);
  const [vaultPda] = derivePositionVaultPda(params.owner, params.position, programId);
  const data = Buffer.from([4, params.closeVault ? 1 : 0]);

  const keys = [
    { pubkey: caller, isSigner: true, isWritable: false },
    { pubkey: configPda, isSigner: false, isWritable: false },
    { pubkey: vaultPda, isSigner: false, isWritable: true },
    { pubkey: params.owner, isSigner: false, isWritable: true },
    { pubkey: params.treasury, isSigner: false, isWritable: true },
  ];
  if (params.includePositionCheck) {
    keys.push({ pubkey: params.position, isSigner: false, isWritable: false });
  }
  return new TransactionInstruction({ programId, keys, data });
}

/** Ix 5: SweepTokenToOwner — strictly `vault_ata -> owner_ata` */
export function buildSweepTokenToOwnerIx(params: {
  owner: PublicKey;
  position: PublicKey;
  vaultAta: PublicKey;
  ownerAta: PublicKey;
  tokenMint: PublicKey;
  tokenProgramId: PublicKey;
  decimals: number;
  amountRaw?: bigint; // 0n = sweep full vault_ata balance
  caller?: PublicKey;
  programId?: PublicKey;
}): TransactionInstruction {
  const programId = params.programId ?? ZAPLABS_VAULT_PROGRAM_ID;
  const caller = params.caller ?? params.owner;
  const [configPda] = deriveConfigPda(programId);
  const [vaultPda] = derivePositionVaultPda(params.owner, params.position, programId);

  const data = Buffer.alloc(10);
  data.writeUInt8(5, 0);
  data.writeBigUInt64LE(params.amountRaw ?? 0n, 1);
  data.writeUInt8(params.decimals, 9);

  return new TransactionInstruction({
    programId,
    keys: [
      { pubkey: caller, isSigner: true, isWritable: false },
      { pubkey: configPda, isSigner: false, isWritable: false },
      { pubkey: vaultPda, isSigner: false, isWritable: false },
      { pubkey: params.vaultAta, isSigner: false, isWritable: true },
      { pubkey: params.ownerAta, isSigner: false, isWritable: true },
      { pubkey: params.tokenMint, isSigner: false, isWritable: false },
      { pubkey: params.tokenProgramId, isSigner: false, isWritable: false },
    ],
    data,
  });
}

/** Ix 6: CloseVaultTokenAccount — closes WSOL or empty vault ATA strictly to `vault_pda` or `owner` */
export function buildCloseVaultTokenAccountIx(params: {
  owner: PublicKey;
  position: PublicKey;
  vaultAta: PublicKey;
  lamportDest: PublicKey;
  tokenProgramId: PublicKey;
  caller?: PublicKey;
  programId?: PublicKey;
}): TransactionInstruction {
  const programId = params.programId ?? ZAPLABS_VAULT_PROGRAM_ID;
  const caller = params.caller ?? params.owner;
  const [configPda] = deriveConfigPda(programId);
  const [vaultPda] = derivePositionVaultPda(params.owner, params.position, programId);

  return new TransactionInstruction({
    programId,
    keys: [
      { pubkey: caller, isSigner: true, isWritable: false },
      { pubkey: configPda, isSigner: false, isWritable: false },
      { pubkey: vaultPda, isSigner: false, isWritable: true },
      { pubkey: params.vaultAta, isSigner: false, isWritable: true },
      { pubkey: params.lamportDest, isSigner: false, isWritable: true },
      { pubkey: params.tokenProgramId, isSigner: false, isWritable: false },
    ],
    data: Buffer.from([6]),
  });
}

/** Ix 7: SetVaultLock — owner-only sovereign lock (`vd[139] = 1` blocks ALL ZapLabs keepers!) */
export function buildSetVaultLockIx(params: {
  owner: PublicKey;
  position: PublicKey;
  locked: boolean;
  programId?: PublicKey;
}): TransactionInstruction {
  const programId = params.programId ?? ZAPLABS_VAULT_PROGRAM_ID;
  const [vaultPda] = derivePositionVaultPda(params.owner, params.position, programId);
  return new TransactionInstruction({
    programId,
    keys: [
      { pubkey: params.owner, isSigner: true, isWritable: false },
      { pubkey: vaultPda, isSigner: false, isWritable: true },
    ],
    data: Buffer.from([7, params.locked ? 1 : 0]),
  });
}

/**
 * Translates Meteora SDK transaction instructions for an owner-signed PositionVault PDA:
 * - Rewrites `vaultPda` payer slots on ATA / BinArray setup instructions to `owner`
 * - Wraps whitelisted Meteora DLMM instructions inside Pinocchio `Ix 3` (`MeteoraCpi`)
 * - Drops raw vault-signed `CloseAccount` / `SyncNative` / `SystemTransfer` instructions (handled explicitly)
 */
export function translateMeteoraInstructionsForOwnerVault(params: {
  owner: PublicKey;
  position: PublicKey;
  vaultPda: PublicKey;
  instructions: TransactionInstruction[];
  programId?: PublicKey;
  /**
   * R3-CRIT-3 FIX: When caller already funded & synced `vaultWsolAta` in Tx 1 (`open`),
   * strip Meteora SDK's redundant `SystemProgram.transfer(vaultPda -> vaultWsolAta)` and `SyncNative`
   * so owner is NEVER double-charged SOL!
   */
  skipVaultWsolWrap?: boolean;
}): {
  setupInstructions: TransactionInstruction[];
  vaultCpiInstructions: TransactionInstruction[];
} {
  const programId = params.programId ?? ZAPLABS_VAULT_PROGRAM_ID;
  const setupInstructions: TransactionInstruction[] = [];
  const vaultCpiInstructions: TransactionInstruction[] = [];

  for (const ix of params.instructions) {
    if (ix.programId.equals(ComputeBudgetProgram.programId)) continue;

    if (ix.programId.equals(ASSOCIATED_TOKEN_PROGRAM_ID)) {
      setupInstructions.push(
        new TransactionInstruction({
          programId: ix.programId,
          data: ix.data,
          keys: ix.keys.map((k, idx) =>
            idx === 0 && k.pubkey.equals(params.vaultPda)
              ? { pubkey: params.owner, isSigner: true, isWritable: true }
              : k
          ),
        })
      );
      continue;
    }

    if (ix.programId.equals(METEORA_DLMM_PROGRAM_ID)) {
      if (ix.data.length < 8) {
        throw new Error("[zaplabs-pro] Refusing malformed Meteora DLMM instruction (<8 bytes)");
      }
      const discKey = Array.from(ix.data.subarray(0, 8)).join(",");
      if (ALLOWED_SETUP_METEORA_DISCS.has(discKey)) {
        setupInstructions.push(
          new TransactionInstruction({
            programId: ix.programId,
            data: ix.data,
            keys: ix.keys.map((k) =>
              k.pubkey.equals(params.vaultPda) && k.isSigner
                ? { pubkey: params.owner, isSigner: true, isWritable: true }
                : k
            ),
          })
        );
        continue;
      }

      if (isWhitelistedMeteoraVaultIx(ix)) {
        const initPosDiscs = new Set([
          "219,192,234,71,190,191,102,80",
          "46,82,125,146,85,141,228,153",
        ]);
        const isInitPos = initPosDiscs.has(discKey);
        const rewritten = new TransactionInstruction({
          programId: ix.programId,
          data: ix.data,
          keys: ix.keys.map((k, idx) =>
            isInitPos && idx === 0 && k.pubkey.equals(params.vaultPda)
              ? { pubkey: params.owner, isSigner: true, isWritable: true }
              : k
          ),
        });
        vaultCpiInstructions.push(
          buildMeteoraVaultCpiIx({
            programId,
            caller: params.owner,
            owner: params.owner,
            position: params.position,
            meteoraIx: rewritten,
          })
        );
        continue;
      }

      // R3-HIGH-7 FIX: Fail closed on any non-whitelisted Meteora DLMM instruction (parity with vaultProgram.ts)
      throw new Error(
        `[zaplabs-pro] Refusing non-whitelisted Meteora DLMM instruction (disc=${discKey})`
      );
    }

    // SystemProgram transfer/wrap funded by vaultPda -> owner.
    // R4-HIGH-2 FIX: When skipVaultWsolWrap is true, strip ONLY SystemProgram.transfer whose
    // exact destination is `vaultWsolAta` (never arbitrary unrelated SystemProgram transfers!).
    if (ix.programId.equals(SystemProgram.programId)) {
      const vaultWsolAta = getAssociatedTokenAddressSync(WSOL_MINT, params.vaultPda, true, TOKEN_PROGRAM_ID);
      const hasVaultSigner = ix.keys.some((k) => k.pubkey.equals(params.vaultPda) && k.isSigner);
      const isTransferToVaultWsol =
        ix.data.length >= 4 &&
        ix.data.readUInt32LE(0) === 2 && // SystemInstruction::Transfer
        ix.keys.length >= 2 &&
        ix.keys[1]!.pubkey.equals(vaultWsolAta);
      if (params.skipVaultWsolWrap && hasVaultSigner && isTransferToVaultWsol) {
        continue;
      }
      if (hasVaultSigner) {
        setupInstructions.push(
          new TransactionInstruction({
            programId: ix.programId,
            data: ix.data,
            keys: ix.keys.map((k) =>
              k.pubkey.equals(params.vaultPda) && k.isSigner
                ? { pubkey: params.owner, isSigner: true, isWritable: true }
                : k
            ),
          })
        );
      } else {
        setupInstructions.push(ix);
      }
      continue;
    }

    // Drop vault-signed SPL CloseAccount (handled explicitly by Ix 6); strip SyncNative ONLY on vaultWsolAta when skipped
    if (ix.programId.equals(TOKEN_PROGRAM_ID) || ix.programId.equals(TOKEN_2022_PROGRAM_ID)) {
      const tag = ix.data[0];
      if (tag === 9) continue; // CloseAccount handled via Ix 6 in settleVaultToOwner
      if (tag === 17) {
        const vaultWsolAta = getAssociatedTokenAddressSync(WSOL_MINT, params.vaultPda, true, TOKEN_PROGRAM_ID);
        const isVaultWsolSync = ix.keys.length >= 1 && ix.keys[0]!.pubkey.equals(vaultWsolAta);
        if (!(params.skipVaultWsolWrap && isVaultWsolSync)) {
          setupInstructions.push(ix); // SyncNative
        }
        continue;
      }
    }
  }

  return {
    setupInstructions: dedupeInstructions(setupInstructions),
    vaultCpiInstructions,
  };
}
