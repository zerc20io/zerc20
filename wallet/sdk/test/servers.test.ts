import { concat, decodeFunctionData, encodeFunctionResult, hexToBytes, numberToHex } from 'viem';
import { beforeAll, expect, test } from 'vitest';
import { Chain, ledgerAbi, verifierAbi } from '../src/chain.js';
import type { Ctx } from '../src/context.js';
import { core, initCore } from '../src/core.js';
import { type ChainConfig, LOCAL_CHAIN_ID } from '../src/network.js';
import { Indexer } from '../src/servers.js';
import { emptyWalletState } from '../src/state.js';
import { syncAll } from '../src/sync.js';
import { Wallet } from '../src/wallet.js';

beforeAll(() => initCore());

const addr = (n: number) => numberToHex(n, { size: 20 });
const ROOT = numberToHex(7, { size: 32 });
const config = {
  chainId: LOCAL_CHAIN_ID,
  rpcUrls: ['https://rpc.example'],
  verifier: addr(1),
  indexer: 'https://net.example/indexer',
  asp: 'https://net.example/asp',
  attester: 'https://net.example/attester',
  attesterTrust: { development: true },
  transactRelayer: 'https://net.example/relayer',
  depositRelayer: 'https://net.example/deposits',
} as unknown as ChainConfig;

/** A ledger of two commitments whose only proved root is `ROOT`. */
const rpc = (data: `0x${string}`) => {
  const { functionName, args } = decodeFunctionData({ abi: [...ledgerAbi, ...verifierAbi], data });
  if (functionName === 'ledger') return encodeFunctionResult({ abi: verifierAbi, functionName, result: addr(2) });
  return functionName === 'nextIndex'
    ? encodeFunctionResult({ abi: ledgerAbi, functionName, result: 2n })
    : encodeFunctionResult({ abi: ledgerAbi, functionName: 'provedRoots', result: args?.[1] === 7n });
};
const status = (commitments: number, root: string) => ({
  commitments,
  commitments_final: commitments,
  nullifiers: 0,
  nullifiers_final: 0,
  latest_root: { index: 1, root, matches: true, partial_chunk_root: ROOT, partial_page_root: ROOT },
  mismatch: null,
  indexer: { final_block: 1, cursor: 1 },
});
/** Each host's answers: `own` serves the chain, `foreign` another one, `behind` is an indexer yet to read the last. */
const answers: Record<string, unknown> = {
  'own.example/status': status(2, ROOT),
  'foreign.example/status': status(2, numberToHex(8, { size: 32 })),
  'behind.example/status': status(1, ROOT),
  'own.example/fee': { chainId: Number(LOCAL_CHAIN_ID), fees: {} },
  'foreign.example/fee': { chainId: 1, fees: {} },
  'own.example/attestation': { publicKey: ROOT, attestation: null },
  'foreign.example/attestation': { publicKey: ROOT, attestation: null },
  'own.example/transact': new Response('the witness does not open: fetch /attestation again', { status: 400 }),
  'foreign.example/transact': new Response('chainId is not 1', { status: 400 }),
};
function open() {
  const fetch = (async (url: string) => {
    const a = answers[url.replace('https://', '')];
    return a instanceof Response ? a.clone() : a ? Response.json(a) : new Response('nothing here', { status: 404 });
  }) as typeof globalThis.fetch;
  const chain = new Chain(config, {
    fetch,
    transport: () => () =>
      ({
        config: { key: 'test', name: 'test', type: 'test', request: null },
        request: async ({ params }: { params: [{ data: `0x${string}` }] }) => rpc(params[0].data),
      }) as never,
  });
  const c = { config, chain, indexer: new Indexer(config.indexer, fetch) };
  const circuit = { wasm: 'https://cdn.example/w', zkey: 'https://cdn.example/z' };
  const network = {
    name: 'test',
    storage: { host: 'https://icp0.io' },
    circuits: { joinsplit: circuit, rageexit: circuit },
  };
  const ctx = { network, chains: [c], state: emptyWalletState(addr(3)) } as unknown as Ctx;
  return { c, chain, wallet: new (Wallet as unknown as new (ctx: Ctx) => Wallet)(ctx) };
}

test("a server of the user's own is checked against the wallet's chain", async () => {
  const { wallet } = open();
  const check = (kind: 'indexer' | 'attester' | 'transactRelayer', host: string) =>
    wallet.checkServer(LOCAL_CHAIN_ID, kind, `https://${host}.example`).catch((e: { code?: string }) => e.code);
  for (const kind of ['indexer', 'attester', 'transactRelayer'] as const) {
    expect(await check(kind, 'own'), kind).toBeUndefined();
    expect(await check(kind, 'gone'), kind).toBe('unavailable');
  }
  const wrong = ['foreign', 'behind'].map((host) => check('indexer', host));
  expect(await Promise.all(wrong)).toEqual(['invalid', 'unavailable']);
  expect(await check('attester', 'foreign')).toBe('invalid');
  expect(await check('transactRelayer', 'foreign')).toBe('invalid');
}, 30_000);

test('an open wallet asks the servers it is set to, and refuses what opening refuses', () => {
  const { c, chain, wallet } = open();
  const own = { indexer: 'https://a.example', attester: 'https://b.example', transactRelayer: 'https://c.example' };
  wallet.setServers(LOCAL_CHAIN_ID, own);
  expect(chain.config).toEqual({ ...config, ...own });
  expect([c.config, c.indexer.url]).toEqual([chain.config, own.indexer]);
  expect(() => wallet.setServers(LOCAL_CHAIN_ID, { ...own, indexer: 'http://a.example' })).toThrow('not https');
  expect(chain.config.indexer).toBe(own.indexer);
});

test('a deposit one indexer left out is found once the wallet reads another', async () => {
  const burn = addr(5);
  const tag = core.transferTag(1, burn);
  // the transfer's commitment, whose first field is the token under the transfers' own tag
  const fields = [(0xddf252adn << 32n) | 1n, 4n, 5n, 9n];
  const bytes = (words: (bigint | number)[], size: number) =>
    hexToBytes(concat(words.map((w) => numberToHex(w, { size }))));
  const indexer = (url: string, tags: number[]) => ({
    url,
    status: async () => ({ commitments: 2, commitmentsFinal: 2, nullifiers: 0, nullifiersFinal: 0 }),
    page: async (list: string) => (list === 'tags' ? bytes(tags, 4) : new Uint8Array()),
    commitments: async () => ({ entries: bytes([...fields, 0n, 0n, 0n, 0n], 32) }),
  });
  const watch = { key: numberToHex(tag, { size: 4 }), from: 1, scannedTo: 1 };
  const deposit = { chainId: 1n, tokenId: 1, address: burn, watches: [{ tokenId: 1, watch }], found: [] as object[] };
  const chain = { tokens: async () => [{ tokenId: 1 }] };
  const c = { config: { chainId: 1n }, chain, indexer: indexer('https://liar.example', [0, 0]), asp: {} };
  const ctx = {
    owners: new Map(),
    chains: [c],
    state: { ...emptyWalletState(addr(3)), deposits: [deposit] },
    storage: { actor: { log_length: () => Promise.reject(new Error('down')) } },
    save: async () => {},
  } as unknown as Ctx;
  await syncAll(ctx);
  expect(watch.scannedTo).toBe(2);
  // the same indexer is not read again from the start
  c.indexer = indexer('https://liar.example', [tag, 0]);
  await syncAll(ctx);
  expect([watch.from, watch.scannedTo]).toEqual([1, 2]);
  c.indexer = indexer('https://honest.example', [tag, 0]);
  await syncAll(ctx);
  expect(deposit.found).toMatchObject([{ index: 0, amount: 9n }]);
});
