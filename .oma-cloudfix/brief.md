# Tau Ceti review-fix worker (headless, on a GitHub runner)

You fix ONE open Tau Ceti pull request (#61826, roadmap `GraphSymmetryAndCayleyGraphs`, target `vertex-transitive-maximum-matching`). This checkout is the
pull request's current head. Tau Ceti's AI reviewer requested changes; the blocking findings are in
`.oma-cloudfix/findings.md`. Read, in this order: `.oma-cloudfix/findings.md`, `.oma-cloudfix/roadmap.md` (the
official worker instructions, in full), `.oma-cloudfix/rubrics/` (`_common.md` first, then the rubric files named
in the findings), `.oma-cloudfix/pr_body.md` (the current PR description), then the PR's Lean files.

## Task
- Apply EVERY finding in findings.md, exactly as its `_Fix:_` says, unless it is wrong; then say why in `fix.md`.
  Fix only these findings: no other refactors, no new results. Statements of roadmap targets stay unchanged.
- Moving declarations to another file (placement / api-design findings): move them into the file the finding
  names (an existing file on main may be edited for this), with their docstrings; keep their names; update the
  imports of every file that used them (grep `TauCeti/` for each moved name) and the module docstrings of both
  files (Main declarations lists). If the target file would need a new heavy import, prefer a new small leaf
  file in the same folder and say so. A moved file is moved with `git mv`.
- A lemma that should be factored out (proof-quality): state it once, as a public or private lemma at the most
  general natural level, and use it at every place that re-derived it.
- After the edits: `lake build <Module>` for EVERY module you changed and every module that imports one of them
  (grep `TauCeti/` for `import <Module>`); all must build with no errors and no warnings. Check `#print axioms`
  of the main theorems (scratch file in `.oma-cloudfix/tmp/`, run with `lake env lean`).

## What is different on this runner
- There is no network, no `gh`, no git commit and no push; the lead commits, pushes and re-runs the review.
- Your result is the working tree: every change you leave under `TauCeti/` becomes the patch. Do not edit
  anything in `.oma-cloudfix/` except files in `.oma-cloudfix/out/` (deliverables) and `.oma-cloudfix/tmp/`.
- Mathlib is already built. Never run `lake exe cache get`, `lake update` or a whole-library `lake build`.
- Bash rule of this runner: ONE plain command per call, of the form `lake build <Module>`,
  `lake env lean <file>`, `grep`, `rg`, `ls`, `cat`, `sed`, `head`, `tail`, `wc`, `find`, `mkdir`, `mv`, `rm`, `cp`,
  `git status`, `git diff`, `git log`, `git show`, `git mv`. A call with `;`, `&&`, a redirect, `echo`, `timeout`
  or `cd` is refused without running, and so is any other program. Avoid pipes.
- Budget: at most 150 turns and 110 minutes, cut off without warning. Keep the tree compiling after
  every step; write the deliverables before about three quarters of the turns are used.

## Hard rules
- Code only under `TauCeti/`. Do NOT edit the root `TauCeti.lean`, `Scripts/`, `.github/`, the lakefile,
  `lake-manifest.json` or `lean-toolchain`.
- No `sorry`, no `native_decide`, no new axioms, no `maxHeartbeats`, no `set_option`, no silenced linter. Allowed
  axioms: `propext`, `Classical.choice`, `Quot.sound`.
- Module system: `module`, `public import`, `public section`, as in the existing files. Lines of at most 100
  characters, LF line endings. Docstring on every public declaration; docstrings state results, never proofs.
- Before every new declaration grep Mathlib (`.lake/packages/mathlib/Mathlib`, one subfolder at a time) and
  `TauCeti/` for an existing version, and reuse it. Look names up in the source before using them.
- Known traps: `@[simps]` on a non-`@[expose]` def fails; an exported theorem proved by term `rfl` about a
  non-exposed definition fails (use `by rfl`); numeric projections `h.1`/`x.2` are flagged by the linter where a
  named projection exists (`.property`, `.le`, ...); when a proof moves namespace, qualify lemma names.
- Never write the words "roadmap", "independently", "sorry" or "not found" into a Lean file.

## Deliverables (write them into `.oma-cloudfix/out/` before you stop)
- `pr_body.md`: the full updated PR description: `.oma-cloudfix/pr_body.md` with every part the fix changes
  brought up to date (file list, declaration names, proof sketch, `Quality pass:` block, verification). Keep the
  opening "This PR ...", the `Roadmap: GraphSymmetryAndCayleyGraphs` line, the target marker
  `<!--tauceti-target:v1 {"focus":"GraphSymmetryAndCayleyGraphs","id":"vertex-transitive-maximum-matching"}-->` and the footer unchanged. Q3 must list EVERY
  hypothesis and instance argument of every declaration the PR adds (private ones too), each with a concrete
  counterexample or marked dropped/derived; write it from the final code.
- `fix.md`: for each finding: what you changed (file, declarations) or why not; the last build command of each
  module with its result; the `#print axioms` output.
- `commit_msg.txt`: one line, e.g. `refactor: move unitNetwork next to the network API`.
