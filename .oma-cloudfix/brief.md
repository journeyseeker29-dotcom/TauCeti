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
Roadmap `DistanceRegularGraphsCodesAndPolygons`, section 6.2 and 6.3: Lloyd's theorem (schemes and Hamming codes). Target id (slug): `lloyd-theorem`.
The section of the roadmap README and the signatures of the roadmap's `Suggested.lean` are in
`.oma-cloudfix/findings.md`. Keep every Suggested.lean signature exactly (name, binders, statement) unless it
is wrong or does not typecheck; a deviation is a roadmap correction and must be explained in your report.
- Targets: `IsPerfectSet.sum_eigenmatrix_eq_zero` (6.2), `sum_krawtchouk_eq_zero_of_isPerfect`,
  `card_lloyd_zeros_of_isPerfect` (6.3) and `IsPerfectCode` with its link, as in Suggested.lean. Read both sections.
- On main ALREADY (6.1 is done; reuse, do not redo): `TauCeti/Combinatorics/AssociationScheme/PerfectSet.lean`
  (`IsPerfectSet`, `card_mul_sum_valency`), `.../AssociationScheme/{Basic,Delsarte,Hamming,Metric,ClassGraph}.lean`
  (eigenmatrix / dual eigenmatrix if present; grep `eigenmatrix|P matrix|firstEigenmatrix`), Krawtchouk polynomials
  `TauCeti/InformationTheory/Coding/Krawtchouk/{Basic,Kernel,MacWilliams}.lean`,
  `TauCeti/InformationTheory/Coding/Bounds/Delsarte.lean`, `TauCeti/Analysis/SpecialFunctions/Krawtchouk.lean`.
  The Suggested local copy of BoundsOnCodes (lines 233-250) exists on main: use the main names.
- Route: perfect e-set C: the characteristic vector of C convolved with the ball indicator is the all-ones vector; take
  its image under the eigenspace projections E_j: for j != 0, E_j(1_C) != 0 for at least e of the j's (outer
  distribution), so the ball polynomial sum_{i<=e} P_{ij} vanishes; for Hamming schemes P_{ij} = K_i(j) and
  sum_{i<=e} K_i(x) = Psi_e(x) (Lloyd polynomial) has e distinct integer zeros in 1..n.
- New leaf file, e.g. `TauCeti/Combinatorics/AssociationScheme/Lloyd.lean`.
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
  the roadmap README target, gives a short proof sketch, has the standalone line `Roadmap: DistanceRegularGraphsCodesAndPolygons`, the
  marker `<!--tauceti-target:v1 {"focus":"DistanceRegularGraphsCodesAndPolygons","id":"lloyd-theorem"}-->`, the completed `Quality pass:` block
  from `.github/pull_request_template.md`, and a verification paragraph saying exactly what was built (targeted
  `lake build <Module>` on a Linux runner; `lake test` and `lake lint` not run, left to CI).
- `fix.md`: your report: files added; every declaration (name and one-line statement); which Suggested.lean
  signatures were kept and which changed (why); what was NOT done and why; the last build command with its
  result; the `#print axioms` output for the main theorems.
- `commit_msg.txt`: one line, `feat: <subject>`.
