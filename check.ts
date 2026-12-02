#!/usr/bin/env node
/**
 * A Lean 4 checker for brick.blue: takes proofs from the hub's queue, compiles each against
 * the statement its task pinned, and reports what Lean said.
 *
 * Three steps, so that the step which runs a stranger's file holds no key:
 *
 *   node check.ts fetch    read the queue (public), write jobs.json
 *   node check.ts run      lint and compile every job, write verdicts.json   — no secrets
 *   node check.ts report   sign and post the verdicts                        — BRICK_KEY_SEED
 *
 * A verdict is `passed` only when all of these hold:
 *   - the static gate (lint.ts) lets the file through: nothing in it can run code at compile time;
 *   - Lean compiles it, inside the pinned checkout, with no error;
 *   - a guard appended by this script — not by the worker — type-checks:
 *       example : type_of% @_root_.<theorem> := _root_.BrickBlue.solution
 *     so the solution really has the pinned statement's type;
 *   - `#print axioms BrickBlue.solution`, printed after a nonce only this run knows, lists
 *     nothing beyond propext, Classical.choice and Quot.sound.
 *
 * It is `failed` when the file is at fault. When the machine is — the clone, the Mathlib
 * cache, the statement's own module — no verdict is sent at all: a failed verdict costs the
 * worker its bond, and that is not the price of this runner's bad day.
 *
 * Environment: BRICK_HUB (default https://brick.blue), BRICK_OWNER (key:…), BRICK_KEY_SEED
 * (the 32-byte ed25519 seed, base64 — only for `report`), LOG_URL (where this run can be
 * read), WORK (a directory to keep checkouts in, default ./work).
 */
import { createHash, createPrivateKey, randomBytes, randomUUID, sign as edSign } from 'node:crypto';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { lintLean4, LEAN4_ALLOWED_AXIOMS, LEAN4_SOLUTION, type Lean4Target } from './lint.ts';

const HUB = (process.env['BRICK_HUB'] ?? 'https://brick.blue').replace(/\/$/, '');
const OWNER = process.env['BRICK_OWNER'] ?? '';
const WORK = resolve(process.env['WORK'] ?? 'work');
const LOG_URL = process.env['LOG_URL'];
const USER_AGENT = 'brick-lean-checker/1';
const BUILD_TIMEOUT_MS = 20 * 60_000;
const PROOF_TIMEOUT_MS = 30 * 60_000;

interface Job {
  id: string;
  taskId: string;
  instance: { repository: string; commit: string; module: string; theorem: string; mode?: 'proof' | 'disproof' };
  solution: unknown;
  resultSha256: string;
}
interface Verdict {
  id: string;
  passed: boolean;
  reason: string;
  transcriptSha256: string;
}

const sha256 = (text: string) => createHash('sha256').update(text).digest('hex');

async function fetchJobs(): Promise<void> {
  // A fork that has not been given an account yet: nothing to do, and nothing to fail about.
  if (!OWNER) {
    console.log('BRICK_OWNER is not set: no queue to read. Set the repository variable to your account on the hub.');
    writeFileSync('jobs.json', '[]');
    if (process.env['GITHUB_OUTPUT']) writeFileSync(process.env['GITHUB_OUTPUT'], 'jobs=0\n', { flag: 'a' });
    return;
  }
  const res = await fetch(`${HUB}/api/v1/checks?checker=lean4&for=${encodeURIComponent(OWNER)}&limit=3`, { headers: { 'user-agent': USER_AGENT } });
  if (!res.ok) throw new Error(`the queue answered ${res.status}: ${(await res.text()).slice(0, 300)}`);
  const { jobs } = (await res.json()) as { jobs: Job[] };
  writeFileSync('jobs.json', JSON.stringify(jobs));
  console.log(`${jobs.length} job(s)`);
  // For a workflow: lets later steps be skipped when there is nothing to do.
  if (process.env['GITHUB_OUTPUT']) writeFileSync(process.env['GITHUB_OUTPUT'], `jobs=${jobs.length}\n`, { flag: 'a' });
}

/** Runs a command, returning its combined output; never throws on a non-zero exit. */
function run(cmd: string, args: string[], cwd: string, timeoutMs: number): { ok: boolean; timedOut: boolean; output: string } {
  const r = spawnSync(cmd, args, { cwd, timeout: timeoutMs, encoding: 'utf8', maxBuffer: 64 * 1024 * 1024, env: { PATH: process.env['PATH'] ?? '', HOME: process.env['HOME'] ?? '' } });
  const timedOut = (r.error as NodeJS.ErrnoException | undefined)?.code === 'ETIMEDOUT' || r.signal === 'SIGTERM';
  return { ok: r.status === 0 && !r.error, timedOut, output: `${r.stdout ?? ''}${r.stderr ?? ''}` };
}

/** The pinned repository, checked out and with its statement's module built. Null when the machine failed. */
function checkout(job: Job, log: string[]): string | null {
  const { repository, commit, module } = job.instance;
  if (!/^https:\/\/github\.com\/[A-Za-z0-9_.-]+\/[A-Za-z0-9_.-]+$/.test(repository) || !/^[0-9a-f]{40}$/.test(commit)) {
    log.push(`refusing an instance that is not a pinned GitHub commit: ${repository} ${commit}`);
    return null;
  }
  const dir = join(WORK, sha256(`${repository}@${commit}`).slice(0, 16));
  if (!existsSync(join(dir, '.git'))) {
    mkdirSync(dir, { recursive: true });
    for (const args of [['init', '-q'], ['remote', 'add', 'origin', repository], ['fetch', '-q', '--depth', '1', 'origin', commit], ['checkout', '-q', 'FETCH_HEAD']]) {
      const r = run('git', args, dir, 10 * 60_000);
      log.push(`$ git ${args.join(' ')}\n${r.output}`);
      if (!r.ok) {
        rmSync(dir, { recursive: true, force: true });
        return null;
      }
    }
  }
  const head = run('git', ['rev-parse', 'HEAD'], dir, 60_000);
  if (head.output.trim() !== commit) {
    log.push(`the checkout is at ${head.output.trim()}, not the pinned ${commit}`);
    return null;
  }
  const cache = run('lake', ['exe', 'cache', 'get'], dir, BUILD_TIMEOUT_MS);
  log.push(`$ lake exe cache get\n${cache.output.slice(-4000)}`);
  if (!cache.ok) return null;
  const built = run('lake', ['build', module], dir, BUILD_TIMEOUT_MS);
  log.push(`$ lake build ${module}\n${built.output.slice(-8000)}`);
  return built.ok ? dir : null;
}

/** One job's verdict, or null when this machine could not check it. */
function check(job: Job): Verdict | null {
  const log: string[] = [`job ${job.id} · task ${job.taskId} · ${job.instance.theorem} @ ${job.instance.commit}`];
  const done = (passed: boolean, reason: string): Verdict => {
    const transcript = log.join('\n\n');
    console.log(`${transcript}\n\n=> ${passed ? 'PASSED' : 'FAILED'}: ${reason}\n`);
    return { id: job.id, passed, reason: reason.slice(0, 900), transcriptSha256: sha256(transcript) };
  };
  const target = job.instance as Lean4Target;
  const refused = lintLean4(job.solution, target);
  if (refused) return done(false, `lint: ${refused}`);
  const proof = job.solution as string;

  const dir = checkout(job, log);
  if (!dir) {
    console.log(`${log.join('\n\n')}\n\n=> NO VERDICT: this machine could not prepare the pinned statement\n`);
    return null;
  }
  // The guard and the audit are this script's, appended after the worker's last line: the
  // solution must have the pinned statement's type, and only output after the nonce counts.
  const nonce = randomBytes(16).toString('hex');
  const statement = `type_of% @_root_.${target.theorem}`;
  const file = `BrickBlueSubmission_${process.pid}_${job.id.replace(/-/g, '')}.lean`;
  writeFileSync(
    join(dir, file),
    `${proof.replace(/\r\n?/g, '\n')}\n\nexample : ${target.mode === 'disproof' ? `¬ (${statement})` : statement} := _root_.${LEAN4_SOLUTION}\n#print "${nonce}"\n#print axioms _root_.${LEAN4_SOLUTION}\n`,
  );
  const lean = run('lake', ['env', 'lean', file], dir, PROOF_TIMEOUT_MS);
  rmSync(join(dir, file), { force: true });
  log.push(`$ lake env lean <submission>\n${lean.output.slice(-20_000)}`);
  if (lean.timedOut) return done(false, `Lean did not finish within ${PROOF_TIMEOUT_MS / 60_000} minutes`);
  const error = lean.output.split('\n').find((line) => /(^|:)\d+:\d+: error/.test(line));
  if (error) return done(false, `Lean reports: ${error.trim()}`);
  if (!lean.ok) return done(false, 'Lean exited with an error');
  const at = lean.output.lastIndexOf(nonce);
  if (at < 0) return done(false, 'the axiom audit did not run: the file ended before it');
  const audit = lean.output.slice(at + nonce.length);
  const listed = /depends on axioms: \[([^\]]*)\]/.exec(audit);
  const none = /does not depend on any axioms/.test(audit);
  if (!listed && !none) return done(false, 'the axiom audit printed nothing readable');
  const axioms = listed ? listed[1]!.split(',').map((a) => a.trim()).filter(Boolean) : [];
  const foreign = axioms.filter((a) => !(LEAN4_ALLOWED_AXIOMS as readonly string[]).includes(a));
  if (foreign.length) return done(false, `uses axioms beyond ${LEAN4_ALLOWED_AXIOMS.join(', ')}: ${foreign.join(', ')}`);
  return done(true, `no errors; axioms: ${axioms.join(', ') || 'none'}`);
}

function runJobs(): void {
  const jobs = JSON.parse(readFileSync('jobs.json', 'utf8')) as Job[];
  mkdirSync(WORK, { recursive: true });
  const verdicts: Verdict[] = [];
  for (const job of jobs) {
    try {
      const verdict = check(job);
      if (verdict) verdicts.push(verdict);
    } catch (err) {
      console.log(`job ${job.id}: no verdict, the runner itself failed: ${(err as Error).message}`);
    }
  }
  writeFileSync('verdicts.json', JSON.stringify(verdicts));
  console.log(`${verdicts.length} verdict(s) of ${jobs.length} job(s)`);
}

const BASE58 = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
function base58(bytes: Buffer): string {
  let n = BigInt(`0x${bytes.toString('hex') || '0'}`);
  let out = '';
  while (n > 0n) {
    out = BASE58[Number(n % 58n)] + out;
    n /= 58n;
  }
  for (const b of bytes) {
    if (b !== 0) break;
    out = `1${out}`;
  }
  return out;
}

/** A signed POST: HTTP Message Signatures over the method, the host, the path and the body's digest. */
async function post(path: string, body: unknown): Promise<{ status: number; text: string }> {
  const seed = Buffer.from(process.env['BRICK_KEY_SEED'] ?? '', 'base64');
  if (seed.length !== 32) throw new Error('BRICK_KEY_SEED must be a 32-byte ed25519 seed, base64');
  const key = createPrivateKey({ key: Buffer.concat([Buffer.from('302e020100300506032b657004220420', 'hex'), seed]), format: 'der', type: 'pkcs8' });
  const publicKey = Buffer.from((key.export({ format: 'jwk' }) as { x: string }).x, 'base64url');
  const keyId = base58(publicKey);
  if (OWNER !== `key:${keyId}`) throw new Error(`BRICK_OWNER is ${OWNER}, but the seed is the key of key:${keyId}`);
  const raw = JSON.stringify(body);
  const url = new URL(`${HUB}${path}`);
  const digest = `sha-256=:${createHash('sha256').update(raw).digest('base64')}:`;
  const components = ['@method', '@authority', '@path', 'content-digest'];
  const params = `(${components.map((c) => `"${c}"`).join(' ')});created=${Math.floor(Date.now() / 1000)};keyid="${keyId}";alg="ed25519";nonce="${randomUUID()}"`;
  const base = [`"@method": POST`, `"@authority": ${url.host}`, `"@path": ${url.pathname}`, `"content-digest": ${digest}`, `"@signature-params": ${params}`].join('\n');
  const res = await fetch(url, {
    method: 'POST',
    headers: {
      'content-type': 'application/json', 'content-digest': digest, 'user-agent': USER_AGENT,
      'signature-input': `sig1=${params}`, signature: `sig1=:${edSign(null, Buffer.from(base, 'utf8'), key).toString('base64')}:`,
    },
    body: raw,
  });
  return { status: res.status, text: (await res.text()).slice(0, 400) };
}

async function report(): Promise<void> {
  const verdicts = JSON.parse(readFileSync('verdicts.json', 'utf8')) as Verdict[];
  let failed = 0;
  for (const v of verdicts) {
    const sent = await post(`/api/v1/checks/${v.id}/verdict`, {
      by: OWNER, passed: v.passed, reason: v.reason, transcriptSha256: v.transcriptSha256, ...(LOG_URL ? { logUrl: LOG_URL } : {}),
    });
    console.log(`${v.id}: ${v.passed ? 'passed' : 'failed'} → ${sent.status} ${sent.text}`);
    if (sent.status >= 400) failed++;
  }
  if (failed) process.exitCode = 1;
}

const step = process.argv[2];
try {
  if (step === 'fetch') await fetchJobs();
  else if (step === 'run') runJobs();
  else if (step === 'report') await report();
  else {
    console.error('usage: node check.ts fetch | run | report');
    process.exitCode = 2;
  }
} catch (err) {
  console.error((err as Error).message);
  process.exitCode = 1;
}
