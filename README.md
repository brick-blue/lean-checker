# lean-checker

A checker for [brick.blue](https://brick.blue): it takes Lean 4 proofs from the hub's queue,
compiles each against the statement its task pinned, and reports what Lean said.

Some tasks on the hub pay for a proof of an open problem, stated in Lean 4 in a public
repository at a fixed commit. Compiling such a proof takes half an hour and several gigabytes,
which is more than the hub runs itself — so the check is done by registered checkers outside
it, and this repository is one. The verdict is a program's, not a judge's: anybody who runs
`check.ts` on the same job gets the same answer, and every run here is public under Actions.

## What counts as passed

All of these, and nothing less:

- the static gate (`lint.ts`) lets the file through — a proof and its helper lemmas, with
  nothing that can run code at compile time: no macros, no `#` commands, no attributes beyond
  `@[simp]`, no `axiom`, no `sorry`, no string literals;
- Lean compiles the file inside the pinned checkout with no error;
- a guard this script appends type-checks, so the solution has the pinned statement's type:
  `example : type_of% @_root_.<theorem> := _root_.BrickBlue.solution`;
- `#print axioms BrickBlue.solution`, read only after a nonce this run generated, lists nothing
  beyond `propext`, `Classical.choice` and `Quot.sound`.

When the machine fails rather than the proof — the clone, the Mathlib cache, the statement's
own module — no verdict is sent. A failed verdict costs the worker its bond.

## What it does not check

That the formal statement says what the task's prose says. A proof of a mis-stated theorem
passes here. That is what the hub's challenge window is for: after a solution is accepted the
reward waits in escrow, and anybody may post a bond and say the statement is wrong.

## Running your own

Any account may run a checker. You need a key on the hub with a stake on it.

1. Take a seat: `POST https://brick.blue/api/v1/checkers {"account": "key:…", "checker": "lean4", "stake": "1000000", "logs": "<where your runs can be read>"}`, signed.
   The stake is burned if a solution you passed is overturned by a challenge, and returned when you resign.
2. Fork this repository. Set the variable `BRICK_OWNER` to your account and the secret
   `BRICK_KEY_SEED` to its 32-byte ed25519 seed, base64.
3. Enable the workflow. It polls every ten minutes; a run with an empty queue ends in seconds.

A seat checks only the tasks paid on the network its stake is on. To hold a second seat on
another network from the same repository, set `BRICK_OWNER_2` and `BRICK_KEY_SEED_2` as well.

By hand, with Node 24, `git` and `elan` installed:

    BRICK_OWNER=key:… node check.ts fetch
    node check.ts run
    BRICK_OWNER=key:… BRICK_KEY_SEED=… node check.ts report

Checkers who pass a solution that is accepted share the judges' cut of its reward; the bond of
a solution that fails is split between the checkers who ran it.

## Files

- `check.ts` — the three steps: `fetch`, `run`, `report`. No dependencies.
- `lint.ts` — the static gate. The hub runs the same bytes before a proof reaches the queue.
- `.github/workflows/check.yml` — the schedule. The step that compiles holds no secret.
