import { x25519 } from '@noble/curves/ed25519.js';
import { bytesToHex, hexToBytes } from 'viem';
import { beforeAll, expect, test } from 'vitest';
import { Chain } from '../src/chain.js';
import { initCore } from '../src/core.js';
import { type ChainConfig, LOCAL_CHAIN_ID } from '../src/network.js';
import { Later, attest, enclaveKey, relay } from '../src/services.js';

const config = {
  chainId: LOCAL_CHAIN_ID,
  rpcUrls: ['https://rpc.example'],
  attester: 'https://attester.example',
  transactRelayer: 'https://relayer.example',
  attesterTrust: { development: true },
} as unknown as ChainConfig;
/** What the attester answers a statement with, and the relayer a request. */
let answer = new Response();
/** The servers asked, but for the attester's key. */
const asked: string[] = [];
const publicKey = bytesToHex(x25519.getPublicKey(new Uint8Array(32).fill(9)));
/** The servers, asked through the app's fetch rather than the platform's. Like a platform's, it throws when called as
 * an object's method. */
const chain = new Chain(config, {
  fetch: async function (this: unknown, url) {
    if (this !== undefined) throw new TypeError('Illegal invocation');
    if (String(url).endsWith('/attestation')) return Response.json({ publicKey, attestation: null });
    asked.push(String(url));
    return answer.clone();
  } as typeof fetch,
});

beforeAll(() => initCore());

test('an attester signs a transact, a merge and a rage exit, each asked at its own path', async () => {
  answer = Response.json({ attestation: '0x01' });
  asked.length = 0;
  for (const path of ['transact', 'merge', 'rage-exit'] as const)
    expect(await attest(chain, path, {}, '{}', 2)).toBe('0x01');
  expect(asked).toEqual(['transact', 'merge', 'rage-exit'].map((path) => `https://attester.example/${path}`));
});

test('a witness the enclave refuses fails the attestation for good; an enclave that is down says to come back later', async () => {
  const cases = [
    [503, 'the enclave is unavailable', 'unavailable', true],
    [502, 'Bad Gateway', 'unavailable', false],
    [400, 'the statement does not match the witness', 'invalid', false],
  ] as const;
  for (const [status, body, code, later] of cases) {
    answer = new Response(body, { status });
    const e = await attest(chain, 'transact', {}, '{}').catch((e: unknown) => e);
    expect(e).toMatchObject({ code, message: `attester: ${body}` });
    expect(e instanceof Later).toBe(later);
  }
});

test("a recipient the relayer's screening refuses fails the relay for good; its quota or an outage says to come back later", async () => {
  const cases = [
    [400, 'RecipientRefused: the withdrawal recipient fails screening', 'recipient-refused', false],
    [429, 'these notes were screened too often; retry in a few minutes', 'unavailable', true],
    [503, 'screening the recipient failed; retry later', 'unavailable', true],
    [502, 'Bad Gateway', 'unavailable', false],
  ] as const;
  for (const [status, body, code, later] of cases) {
    answer = new Response(body, { status });
    const e = await relay(chain, config.transactRelayer, {}).catch((e: unknown) => e);
    expect(e).toMatchObject({ code, message: `transact-relayer: ${body}` });
    expect(e instanceof Later).toBe(later);
  }
});

test('a refused relay says whether an input is spent already, and whether a fresh proof would pass', async () => {
  // as alloy words the verifier's revert in estimating it
  const revert = (data: string) =>
    `server returned an error response: error code 3: execution reverted, data: "${data}"`;
  const cases = [
    // NullifierAlreadyUsed
    [
      'server returned an error response: error code 3: execution reverted: custom error 0xdc215c0a: 0dc3, data: "0xdc215c0a0dc3"',
      { spent: true, stale: false },
    ],
    // UnprovedRoot, UnacceptedAspRoot, UnauthorizedAttestation: the root or the attester changed under the request
    [revert('0xb8c643030001'), { spent: false, stale: true }],
    [revert('0x799ab77c0001'), { spent: false, stale: true }],
    [revert('0x3b9f6ef50001'), { spent: false, stale: true }],
    // TokenPaused, and the relayer's own rules: the same whatever the proof
    [revert('0x9d81b02f0001'), { spent: false, stale: false }],
    ['pays 1, the fee is 2', { spent: false, stale: false }],
    ['takes 1955167 gas, more than the fee pays for (900000)', { spent: false, stale: false }],
  ] as const;
  for (const [body, told] of cases) {
    answer = new Response(body, { status: 400 });
    expect(await relay(chain, config.transactRelayer, {})).toEqual({ reverted: body, ...told });
  }
});

test('a local merge prover names its key with no document on a real chain, and is asked nothing off this machine', async () => {
  const asked: string[] = [];
  const real = new Chain(
    { ...config, chainId: 1n },
    {
      fetch: ((url) => {
        asked.push(String(url));
        return Promise.resolve(Response.json({ publicKey, attestation: null }));
      }) as typeof fetch,
    },
  );
  const key = await enclaveKey(real, 'http://127.0.0.1:3006/enclave', { local: true }, 'merge prover');
  expect(key).toEqual(hexToBytes(publicKey));
  await expect(
    enclaveKey(real, 'https://prover.example/enclave', { local: true }, 'merge prover'),
  ).rejects.toMatchObject({
    code: 'attester-unverified',
  });
  expect(asked).toEqual(['http://127.0.0.1:3006/enclave']);
});
