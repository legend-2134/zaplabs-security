/**
 * Local Keypair Loader with Strict File-Permission Guard (`0600`) & FD-Level TOCTOU Protection.
 * SECURITY: NEVER accepts raw private keys on CLI argv (which leak via `ps aux` / shell history).
 */
import { closeSync, existsSync, fstatSync, openSync, readFileSync } from "fs";
import { Keypair } from "@solana/web3.js";
import bs58 from "bs58";

const RAW_BASE58_SECRET_RE = /^[1-9A-HJ-NP-Za-km-z]{80,96}$/;

export function assertNotRawSecretArg(arg: string): void {
  const trimmed = arg.trim();
  if (trimmed.startsWith("[") && trimmed.endsWith("]")) {
    throw new Error(
      "SECURITY: Refusing raw JSON private key on CLI argv (leaks in process list). Pass a chmod-600 keypair file path via --keypair or SOLANA_KEYPAIR."
    );
  }
  if (RAW_BASE58_SECRET_RE.test(trimmed) && !existsSync(trimmed)) {
    throw new Error(
      "SECURITY: Refusing raw base58 private key on CLI argv (leaks in process list). Pass a chmod-600 keypair file path via --keypair or SOLANA_KEYPAIR."
    );
  }
}

export function loadKeypairFromFile(
  filePath: string,
  options?: { allowInsecurePerms?: boolean }
): Keypair {
  assertNotRawSecretArg(filePath);
  if (!existsSync(filePath)) {
    throw new Error(`Keypair file not found: ${filePath}`);
  }

  // R3-MED-3 FIX: Open file descriptor once and fstat+read that exact fd to eliminate symlink TOCTOU
  // and reject non-regular files (directories, FIFOs, devices).
  let fd: number;
  try {
    fd = openSync(filePath, "r");
  } catch (err) {
    throw new Error(
      `Unable to open keypair file ${filePath}: ${err instanceof Error ? err.message : String(err)}`
    );
  }

  let raw: string;
  try {
    const st = fstatSync(fd);
    if (!st.isFile()) {
      throw new Error(`SECURITY: Keypair path ${filePath} is not a regular file`);
    }

    // POSIX permission check: reject group/world readable/writable/executable keypair files (> 0600)
    if (process.platform !== "win32") {
      const mode = st.mode & 0o777;
      if ((mode & 0o077) !== 0) {
        const octal = mode.toString(8).padStart(4, "0");
        if (!options?.allowInsecurePerms) {
          throw new Error(
            `SECURITY: Keypair file ${filePath} has insecure permissions (${octal}). Run \`chmod 600 ${filePath}\` (or pass --allow-insecure-perms to override).`
          );
        }
        console.warn(
          `[zaplabs-pro][WARN] Loading keypair ${filePath} with wide permissions (${octal}) due to --allow-insecure-perms.`
        );
      }
    }

    raw = readFileSync(fd, "utf8").trim();
  } finally {
    closeSync(fd);
  }

  if (raw.startsWith("[")) {
    const arr = JSON.parse(raw) as unknown;
    if (!Array.isArray(arr) || arr.length !== 64) {
      throw new Error(`Invalid Solana keypair JSON array in ${filePath} (expected 64 bytes)`);
    }
    // R3-MED-3 FIX: Strictly validate every element is an integer in [0..255] (prevent silent modulo-256 wrap)
    for (let i = 0; i < arr.length; i++) {
      const b = arr[i];
      if (typeof b !== "number" || !Number.isInteger(b) || b < 0 || b > 255) {
        throw new Error(
          `Invalid byte at index ${i} in keypair JSON ${filePath} (expected integer in 0..255)`
        );
      }
    }
    return Keypair.fromSecretKey(Uint8Array.from(arr as number[]));
  }

  const decoded = bs58.decode(raw);
  if (decoded.length !== 64) {
    throw new Error(`Invalid base58 secret key length (${decoded.length}) in ${filePath}`);
  }
  return Keypair.fromSecretKey(decoded);
}
