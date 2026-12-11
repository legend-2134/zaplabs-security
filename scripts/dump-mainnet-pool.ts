#!/usr/bin/env bun
/**
 * Snapshots one live Meteora DLMM pair from mainnet into tests/fixtures/mainnet-pools/<name>.json for the
 * cloned-pool ZAPPOL01 replay (tests/program-pol-mainnet-clone.test.ts): the LbPair, both mints, both reserves,
 * the oracle, the BinArrayBitmapExtension (when the pair has one) and every existing bin array within
 * `--arrays` of the active one, all read in ONE getMultipleAccounts call so they come from a single slot.
 * Read-only; no keys. SOLANA_RPC_URL overrides the public endpoint.
 *
 *   bun scripts/dump-mainnet-pool.ts <lbPair> <name> [--arrays 3]
 */
import { mkdirSync, writeFileSync } from "fs";
import { join, resolve } from "path";
import BN from "bn.js";
import { PublicKey } from "@solana/web3.js";
import { deriveBinArray, deriveBinArrayBitmapExtension, deriveOracle } from "@meteora-ag/dlmm";

const METEORA = new PublicKey("LBUZKhRxPF3XUpBCjp4YzTKgLccjZhTSDM9YuVaPwxo");
const RPC = process.env.SOLANA_RPC_URL ?? "https://api.mainnet-beta.solana.com";
const [pairArg, name] = process.argv.slice(2);
const ai = process.argv.indexOf("--arrays");
const SPAN = ai > 0 ? Number(process.argv[ai + 1]) : 3;
if (!pairArg || !name || !/^[a-z0-9-]+$/.test(name)) throw new Error("usage: dump-mainnet-pool.ts <lbPair> <name> [--arrays N]");

async function rpc<T>(method: string, params: unknown[]): Promise<T> {
  for (let i = 0; ; i++) {
    const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) });
    const j = (await r.json().catch(() => ({}))) as { result?: T; error?: unknown };
    if (j.result !== undefined) return j.result;
    if (i >= 4) throw new Error(`${method}: ${JSON.stringify(j.error ?? r.status)}`);
    await new Promise((res) => setTimeout(res, 2000 * (i + 1)));
  }
}
type Acc = { lamports: number; owner: string; executable: boolean; data: [string, string] } | null;
const lbPair = new PublicKey(pairArg);

// First read: the pair, to learn mints, reserves and the active bin.
const first = await rpc<{ value: Acc[] }>("getMultipleAccounts", [[lbPair.toBase58()], { encoding: "base64" }]);
const lb = first.value[0];
if (!lb || lb.owner !== METEORA.toBase58()) throw new Error("not a Meteora DLMM pair");
const d = Buffer.from(lb.data[0], "base64");
const key = (o: number) => new PublicKey(d.subarray(o, o + 32));
const active = d.readInt32LE(76);
const activeArray = Math.floor(active / 70);
const wanted: PublicKey[] = [lbPair, key(88), key(120), key(152), key(184), deriveOracle(lbPair, METEORA)[0], deriveBinArrayBitmapExtension(lbPair, METEORA)[0]];
for (let i = activeArray - SPAN; i <= activeArray + SPAN; i++) wanted.push(deriveBinArray(lbPair, new BN(i), METEORA)[0]);

// Second read: everything at one slot (missing bin arrays / extension are simply absent on mainnet).
const snap = await rpc<{ context: { slot: number }; value: Acc[] }>("getMultipleAccounts", [wanted.map((p) => p.toBase58()), { encoding: "base64" }]);
const accounts = wanted
  .map((pk, i) => ({ pk, a: snap.value[i] }))
  .filter((x): x is { pk: PublicKey; a: NonNullable<Acc> } => x.a !== null)
  .map(({ pk, a }) => ({ pubkey: pk.toBase58(), owner: a.owner, lamports: a.lamports, executable: a.executable, data: a.data[0] }));
let unixTimestamp: number | null = null;
for (let s = snap.context.slot; s > snap.context.slot - 20 && unixTimestamp === null; s--) {
  unixTimestamp = await rpc<number | null>("getBlockTime", [s]).catch(() => null);
}
const out = {
  name,
  lbPair: lbPair.toBase58(),
  slot: snap.context.slot,
  unixTimestamp: unixTimestamp ?? Math.floor(Date.now() / 1000),
  activeId: Buffer.from(accounts[0]!.data, "base64").readInt32LE(76),
  binStep: d.readUInt16LE(80),
  accounts,
};
const dir = resolve(import.meta.dir, "../tests/fixtures/mainnet-pools");
mkdirSync(dir, { recursive: true });
writeFileSync(join(dir, `${name}.json`), JSON.stringify(out, null, 1) + "\n");
const arrays = accounts.filter((a) => Buffer.from(a.data, "base64").length === 10136).length;
console.log(`ok ${name}: slot ${out.slot}, active ${out.activeId} (array ${activeArray}), bin_step ${out.binStep}, ${accounts.length} accounts (${arrays} bin arrays, extension ${accounts.some((a) => a.pubkey === wanted[6]!.toBase58()) ? "yes" : "no"})`);
