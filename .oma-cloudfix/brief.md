# Tau Ceti roadmap worker (headless, on a GitHub runner)

You are a Tau Ceti roadmap worker. Implement ONE roadmap target in this checkout of TauCeti (current `main`),
following the official Tau Ceti worker instructions, which are in `.oma-cloudfix/roadmap.md`. Read that file in
full first. Then read the review rubrics in `.oma-cloudfix/rubrics/` (`_common.md` first, then every other file)
BEFORE writing any Lean: your work will be judged by exactly these rubrics.

## What is different on this runner
- There is no network, no `gh`, no git commit and no push. The steps of roadmap.md that need GitHub (intentions
  check, duplicate screen, claim, branch, commit, push, opening the pull request) are done by the lead, not by
  you. Screened on 2026-12-17: no open or merged pull request and no intention covers this target.
- Your result is the working tree: every change you leave under `TauCeti/` becomes the patch. Do not edit
  anything in `.oma-cloudfix/` except files in `.oma-cloudfix/out/` (deliverables) and `.oma-cloudfix/tmp/`
  (scratch files, e.g. for `#print axioms`).
- Mathlib is already built. Never run `lake exe cache get`, `lake update` or a whole-library `lake build`.
  Check your work only with `lake build <Module>` for each module you edit, and with the lean-lsp tools (goal,
  diagnostics, search). The full verification (`lake test`, `lake lint`) runs later in CI; never claim it ran.
- Budget: at most 200 turns and 300 minutes, and the run is cut off without warning. So: build
  early and often and keep the tree compiling after every step. Once about three quarters of the turns are used,
  stop extending, make what you have compile without `sorry`, and write the deliverables. A complete smaller
  piece beats an unfinished large one (the retreat rules of roadmap.md).

## Target
Roadmap `GraphSymmetryAndCayleyGraphs`, section 7.2: Tutte's theorem: cubic s-arc-transitive graphs have s <= 5. Target id (slug): `tutte-five-arc-theorem`.
The section of the roadmap README and the signatures of the roadmap's `Suggested.lean` are in
`.oma-cloudfix/findings.md`. Keep every Suggested.lean signature exactly (name, binders, statement) unless it
is wrong or does not typecheck; a deviation is a roadmap correction and must be explained in your report.
- Target: `le_five_of_isSArcTransitive` as in Suggested.lean (Biggs Theorem 18.6; Godsil-Royle 4.3.3). The other
  two 7.2 items are NOT yours: `IsSArcTransitive.le_egirth` (Tutte's girth bound) is ALREADY on main in
  `TauCeti/Combinatorics/SimpleGraph/SArc.lean` (reuse it), and the Petersen 3-arc-transitivity is in another open PR.
- On main (read first, reuse): `TauCeti/Combinatorics/SimpleGraph/SArc.lean` (`IsSArcTransitive`, s-arcs, the
  girth bound, `IsSArcTransitive.of_succ` if present), `TauCeti/Combinatorics/SimpleGraph/Transitive.lean`, Mathlib
  `MulAction.stabilizer`, orbit-stabilizer, Sylow / p-groups.
- Route (Biggs ch. 18 / Godsil-Royle 4.2-4.3, Weiss's short form if easier): for a cubic s-arc-transitive graph with
  s >= 1 and G = Aut, the stabilizer of an s-arc is trivial when the action is s-arc-regular (take s maximal), so
  |G_v| = 3 * 2^(s-1); the stabilizer of an arc is a 2-group; Tutte's argument on the pointwise stabilizers of
  consecutive vertices along an (s)-arc (the "Tutte-Gardiner" commutator / normal subgroup argument) shows s <= 5.
  This is genuinely hard: build the group-theoretic infrastructure as separate declarations (s-arc regularity of the
  maximal s, |stabilizer of a vertex| = 3 * 2^(s-1), the arc-stabilizer is a 2-group). If the full bound does not
  close, land the strongest complete part (e.g. the stabilizer order formula and s-arc-regularity) sorry-free.
- New leaf file, e.g. `TauCeti/Combinatorics/SimpleGraph/SArc/Tutte.lean`.
- Hard target: land the full statement if you can. If the full proof does not close in time, land a complete,
  sorry-free part (definitions + basic API + the strongest proved intermediate theorem, each its own declaration)
  and say exactly what is missing in the report. Never weaken a Suggested statement silently.
- Do NOT redefine anything that exists in TauCeti or Mathlib (the roadmap's Suggested.lean copies definitions only to
  be standalone); state the targets with the existing definitions and explain any adaptation in the report.
- Duplicate screen done by the lead (2026-12-17, fresh `main`, all open GitHub and Forgejo pull requests, intentions,
  claims): none of the target names exists anywhere. Still grep `TauCeti/` for the CONTENT (not only the names)
  before writing each declaration: a lemma may exist under another name. Reuse what exists.
- Quality pass: for Q3 list EVERY hypothesis of every public declaration you add (private ones too) and give for each
  kept one a concrete counterexample showing it is needed, or drop/weaken it. Write the Q1-Q5 block from the actual
  code at the end, not from memory.

## Hard rules
- Code only under `TauCeti/`. Put new results in a NEW leaf file; do not edit widely imported files. Do NOT edit
  the root `TauCeti.lean`, `Scripts/`, `.github/`, the lakefile, `lake-manifest.json` or `lean-toolchain`.
- No `sorry`, no `native_decide`, no new axioms, no `maxHeartbeats`, no `set_option`, no silenced linter. Allowed
  axioms: `propext`, `Classical.choice`, `Quot.sound` (check the main theorems with `#print axioms` in a scratch
  file under `.oma-cloudfix/tmp/`, run with `lake env lean`).
- The files use the Lean module system (`module`, `public import`, `public section`): copy the header of a
  neighbouring file. `namespace TauCeti` by default, as roadmap.md says, unless the neighbouring files of this
  area do otherwise (follow them and the Suggested.lean namespace). Lines of at most 100 characters. A module
  docstring with main definitions, main results and references; a docstring on every public declaration.
- Before every new declaration search Mathlib (`.lake/packages/mathlib/Mathlib`, grep a subfolder, never the
  whole tree at once) and the relevant subfolder of `TauCeti/` for an existing version, and reuse it.
- Known traps of the module system here: `@[simps]` on a definition that is not `@[expose]` fails; an exported
  theorem proved by term `rfl` about a non-exposed definition fails (use `by rfl` or expose the definition);
  numeric projections such as `h.1`/`x.2` on structures are flagged by the linter where a named projection
  exists; check a lemma's `variable` line for explicit arguments before applying it.
- Tips from experienced filers: 100-300 line pull requests are normal and merge faster; a correct, complete,
  well-documented smaller result is better than a large one with weak API; no section headings in the pull
  request body other than `### Roadmap report`.

## Deliverables (write them into `.oma-cloudfix/out/` before you stop)
- `pr_body.md`: the pull request body in the official format of roadmap.md. It opens with "This PR ...", cites
  the roadmap README target, gives a short proof sketch, has the standalone line `Roadmap: GraphSymmetryAndCayleyGraphs`, the
  marker `<!--tauceti-target:v1 {"focus":"GraphSymmetryAndCayleyGraphs","id":"tutte-five-arc-theorem"}-->`, the completed `Quality pass:` block
  from `.github/pull_request_template.md`, and a verification paragraph saying exactly what was built (targeted
  `lake build <Module>` on a Linux runner; `lake test` and `lake lint` not run, left to CI).
- `fix.md`: your report: files added; every declaration (name and one-line statement); which Suggested.lean
  signatures were kept and which changed (why); what was NOT done and why; the last build command with its
  result; the `#print axioms` output for the main theorems.
- `commit_msg.txt`: one line, `feat: <subject>`.
