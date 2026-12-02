/**
 * The static gate on a Lean 4 proof, run before anything compiles it.
 *
 * Lean runs arbitrary code while it elaborates a file: a macro, an `#eval`, an attribute, an
 * `initialize` block. A checker that compiled whatever it was sent would be running a
 * stranger's program with the checker's own hands. So a submission is a proof and nothing
 * else — one theorem whose type is the pinned statement's, tactics and terms inside it,
 * helper lemmas beside it — and everything that could execute at compile time, declare an
 * axiom, or redefine what the words mean is refused here, on the source text, before Lean
 * is started. The kernel and the axiom audit are the proof; this is the door.
 *
 * A denylist on text is blunt on purpose: it refuses more than it must, and says which line.
 *
 * This file is self-contained and has no imports, so a checker outside the hub runs the very
 * same bytes (deploy/lean-checker/lint.ts is a copy, held identical by a test).
 */

export const LEAN4_PROOF_MAX_BYTES = 512 * 1024;
/** The theorem a submission must state: its type is taken from the pinned declaration. */
export const LEAN4_SOLUTION = 'BrickBlue.solution';
export const LEAN4_ALLOWED_AXIOMS = ['propext', 'Classical.choice', 'Quot.sound'] as const;

export interface Lean4Target {
  /** The module of the pinned repository that holds the statement, e.g. `FormalConjectures.ErdosProblems.«64»`. */
  module: string;
  /** The fully qualified declaration, e.g. `Erdos64.erdos_64`. */
  theorem: string;
  /** `proof` proves the statement; `disproof` proves its negation. */
  mode?: 'proof' | 'disproof';
}

// A module component is a plain identifier or, as formal-conjectures names its numbered files, «64».
const MODULE = /^[A-Za-z_][A-Za-z0-9_]*(\.([A-Za-z_][A-Za-z0-9_]*|«[A-Za-z0-9_]+»))*$/;
const DECLARATION = /^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$/;

/** Why a target cannot be checked, or null. Run at publication. */
export function lean4TargetProblem(target: Record<string, unknown>): string | null {
  if (typeof target['module'] !== 'string' || !MODULE.test(target['module']) || target['module'].length > 200) {
    return 'instance.module must be a Lean module name: dot-separated identifiers, «64» allowed for a numbered file';
  }
  if (typeof target['theorem'] !== 'string' || !DECLARATION.test(target['theorem']) || target['theorem'].length > 200) {
    return 'instance.theorem must be a fully qualified declaration name of plain identifiers';
  }
  if (target['mode'] !== undefined && target['mode'] !== 'proof' && target['mode'] !== 'disproof') {
    return 'instance.mode must be proof or disproof';
  }
  return null;
}

/** The one line a submission must contain, for this target. */
export function lean4Header(target: Lean4Target): string {
  return target.mode === 'disproof'
    ? `theorem ${LEAN4_SOLUTION} : ¬ (type_of% @${target.theorem}) :=`
    : `theorem ${LEAN4_SOLUTION} : type_of% @${target.theorem} :=`;
}

/** The source with comments blanked out, line structure kept. Null when a comment never closes. */
function withoutComments(source: string): string | null {
  let out = '';
  let depth = 0;
  for (let i = 0; i < source.length; i++) {
    const two = source.slice(i, i + 2);
    if (depth > 0) {
      if (two === '/-') {
        depth++;
        i++;
        out += '  ';
      } else if (two === '-/') {
        depth--;
        i++;
        out += '  ';
      } else out += source[i] === '\n' ? '\n' : ' ';
      continue;
    }
    if (two === '/-') {
      depth = 1;
      i++;
      out += '  ';
      continue;
    }
    if (two === '--') {
      while (i < source.length && source[i] !== '\n') {
        out += ' ';
        i++;
      }
      if (i < source.length) out += '\n';
      continue;
    }
    out += source[i];
  }
  return depth === 0 ? out : null;
}

/** Words that run code at compile time, add axioms, or change what the text means. */
const BANNED_WORDS = [
  'sorry', 'admit', 'axiom', 'axioms', 'native_decide', 'unsafe', 'partial', 'opaque', 'implemented_by', 'extern',
  'macro', 'macro_rules', 'syntax', 'elab', 'elab_rules', 'notation', 'infix', 'infixl', 'infixr', 'prefix', 'postfix',
  'initialize', 'builtin_initialize', 'run_cmd', 'run_tac', 'run_elab', 'by_elab', 'attribute', 'meta', 'IO',
  'declare_syntax_cat', 'declare_simp_like_tactic', 'unseal', 'seal', 'export', 'mutual', 'instance', 'deriving',
  'ofReduceBool', 'trustCompiler', 'reduceBool', 'csimp', 'local', 'scoped', 'include', 'omit',
] as const;
const BANNED = new RegExp(`(?<![A-Za-z0-9_.'])(${BANNED_WORDS.join('|')})(?![A-Za-z0-9_'])`);
const ALLOWED_OPTIONS = /^(maxHeartbeats|maxRecDepth|synthInstance\.[A-Za-z]+)$/;

/**
 * Why a proof is refused before it is compiled, or null when it may go to a checker.
 * `proof` is the whole file as the worker wrote it.
 */
export function lintLean4(proof: unknown, target: Lean4Target): string | null {
  if (typeof proof !== 'string' || !proof.trim()) return 'the proof is a string: the whole Lean file';
  if (new TextEncoder().encode(proof).length > LEAN4_PROOF_MAX_BYTES) return `the proof is at most ${LEAN4_PROOF_MAX_BYTES / 1024} KiB`;
  // eslint-disable-next-line no-control-regex
  if (/[\u0000-\u0008\u000b\u000c\u000e-\u001f\u007f]/.test(proof)) return 'the proof contains control characters';
  if (proof.includes('"')) return 'no string literals: a proof has no use for a double quote';
  const code = withoutComments(proof.replace(/\r\n?/g, '\n'));
  if (code === null) return 'a block comment is never closed';

  const lines = code.split('\n');
  const header = lean4Header(target);
  let imports = 0;
  let headers = 0;
  let seenCode = false;
  for (let n = 0; n < lines.length; n++) {
    const line = lines[n]!;
    const text = line.trim();
    if (!text) continue;
    const at = `line ${n + 1}`;
    if (text.startsWith('import ')) {
      if (seenCode) return `${at}: imports come first`;
      const name = text.slice(7).trim();
      if (imports === 0 ? name !== target.module : !/^Mathlib(\.[A-Za-z0-9_]+)*$/.test(name)) {
        return imports === 0
          ? `${at}: the first import is the statement's module: import ${target.module}`
          : `${at}: after the statement's module only Mathlib may be imported`;
      }
      imports++;
      continue;
    }
    seenCode = true;
    if (text.includes('«') || text.includes('»')) return `${at}: no «quoted» identifiers: names are plain`;
    if (text.includes('#')) return `${at}: no # commands`;
    for (const attribute of text.match(/@\[[^\]]*\]?/g) ?? []) {
      if (attribute !== '@[simp]' && attribute !== '@[local simp]') return `${at}: no attributes other than @[simp]`;
    }
    const option = /(?<![A-Za-z0-9_.])set_option\s+(\S+)\s+(\S+)(\s+in\b)?/.exec(text);
    if (option && (!ALLOWED_OPTIONS.test(option[1]!) || !/^\d+$/.test(option[2]!) || !option[3])) {
      return `${at}: set_option only for maxHeartbeats, maxRecDepth or synthInstance.*, with a number, and \`in\``;
    }
    if (/(?<![A-Za-z0-9_.])open\s+Lean\b|(?<![A-Za-z0-9_.])Lean\.(Elab|Meta|Compiler|Environment|IR|Parser|Macro|Syntax|Core)\b/.test(text)) {
      return `${at}: no metaprogramming: Lean's own namespaces stay closed`;
    }
    if (/decide\s*:=\s*true/.test(text)) return `${at}: no decide := true`;
    // `@[simp]` and `local simp` are the two places a banned word may appear.
    const scrubbed = text.replace(/@\[local simp\]/g, '').replace(/\blocal notation\b/g, 'notation');
    const banned = BANNED.exec(scrubbed);
    if (banned) return `${at}: «${banned[1]}» is not allowed in a proof`;
    if (text.includes(LEAN4_SOLUTION)) {
      if (!text.startsWith(header)) return `${at}: the solution is stated exactly as: ${header}`;
      headers++;
      continue;
    }
    // The pinned declaration is named once, in the header: a proof that cites the statement
    // it is proving is assuming it.
    if (new RegExp(`(?<![A-Za-z0-9_.'])${target.theorem.replace(/[.]/g, '\\.')}(?![A-Za-z0-9_'])`).test(text)) {
      return `${at}: ${target.theorem} is named only in the solution's own statement`;
    }
  }
  if (imports === 0) return `the file starts with: import ${target.module}`;
  if (headers !== 1) return `the file states the solution exactly once: ${header}`;
  return null;
}
