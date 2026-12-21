# Zero-Fix Tau Ceti PR Blueprint

> **Purpose:** Eliminate multi-round review churn on `TauCetiProject/TauCeti` so every new PR passes all 11 AI review rubrics on **Round 1** and enters `bors-staging` with zero requested changes.
> **Evidence base:** Full audit of all **50 PRs** authored by `journeyseeker29-dotcom` (**46 reviewed** across **119 review rounds**; 4 unreviewed/closed early) and all **11 official rubrics** in `TauCetiProject/TauCetiReview/rubrics/*.md` + `TauCetiProject/TauCeti/AGENTS.md` + `.github/pull_request_template.md` (as of Dec 19, 2026).

---

## 1. Empirical Diagnosis: Why Our PRs Kept Needing Fixes

Out of **46 reviewed PRs**, only **10 (21.7%)** passed Round 1 with zero failures (9 merged on Round 1: `#59836`, `#60419`, `#60459`, `#60613`, `#60911`, `#61221`, `#61599`, `#61600`, `#61601`). **36 PRs (78.3%)** failed >= 1 rubric on Round 1, and **22 PRs** required 3–8 review rounds.

### Exact Rubric Failure Frequency (N = 46 reviewed PRs, 119 rounds)

| Rubric | Ever-Failed PRs | % of PRs | R1-Fail PRs | Repeat-Fail PRs | Newly Failed in R2+ | Total Fail Instances |
|---|---:|---:|---:|---:|---:|---:|
| `reuse` | **27** | 58.7% | 18 | 8 | 9 | 38 |
| `api-design` | **24** | 52.2% | 18 | 6 | 6 | 33 |
| `generality` | **24** | 52.2% | 11 | 7 | **13** | 31 |
| `quality-pass` | **22** | 47.8% | 16 | **12** | 6 | **40** |
| `proof-quality` | **21** | 45.7% | 16 | 7 | 5 | 29 |
| `placement` | **21** | 45.7% | 14 | 5 | 7 | 26 |
| `documentation` | **15** | 32.6% | 13 | 4 | 2 | 20 |
| `naming` | **9** | 19.6% | 6 | 0 | 3 | 9 |
| `attribution` | **8** | 17.4% | 6 | 1 | 2 | 9 |
| `correctness` | **3** | 6.5% | 2 | 0 | 1 | 3 |
| `scope` | **0** | 0.0% | 0 | 0 | 0 | 0 |

The top **7 rubrics** account for **217 / 238 (91.2%)** of all failure instances.

### The 7 Root Causes Behind ~92% of All Requested Changes

1. **Mechanical `quality-pass` self-sabotage (40 fail instances; #1 repeat failure at 12 PRs):**
   - **Q3 missing counterexamples / incomplete coverage (33/40):** Keeping a hypothesis without a concrete counterexample, only checking public theorems while skipping `private` or *modified* existing theorems (`#61296`, `#61542`, `#62981`), or keeping a hypothesis for convenience/consistency on a `checked` line instead of `declined`.
   - **Stale Quality pass after review-fix commits (19/40):** Pushing a fix commit that adds/renames/modifies a declaration without updating Q1–Q5 (`#61291`, `#61589`, `#61602`).
   - **Q5 contradictions (7/40):** Claiming proofs are <= 50 lines (or marking `checked`) when proofs are 57–145 code lines (`#61604`, `#62940`, `#62981`).
   - **Missing block / vague Q2 (9/40):** `gh pr create --body` skips the PR template; Q2 fails to state what was searched.
2. **Skipping pre-coding Mathlib & TauCeti `main` recon (`reuse`: 27 PRs / 58.7%):**
   - Re-building existing TauCeti/Mathlib layers (`#61280` rebuilt `TauCeti.OrthogonalPolynomials`, `SimpleGraph.hoffmanPolynomial`, `Polynomial.monic_monicThreeTerm`, and Hermitian CFC; `#62981` re-proved `Set.ncard_eq_three`, hand-built `Fintype` instead of `deriving Fintype`, and avoided `SimpleGraph.IsRegularOfDegree`; `#60397` duplicated `StarSet.lean` already on `main`).
3. **Public/private & placement mis-architecture (`api-design` 24 PRs + `placement` 21 PRs):**
   - **Over-exposure:** exporting proof-only helpers (`#62940` exported ~25 helpers with exposed bodies; `#61826` exposed the single-use Tutte-condition helper).
   - **Under-exposure / wrong home:** hiding generic Mathlib-level lemmas as `private` in a leaf file instead of placing them `public` in their canonical home (`#61828`, `#61837` `Isoperimetric.lean`, `#61672`, `#61673` `Sphere.lean`, `#61605`).
   - **Incomplete characteristic API & missing `@[simp]`/`@[grind]` (21/33):** new definitions lacking `*_def`/`mem_*_iff`/intro/elim/`@[ext]`, or using `@[expose]`/`rfl` instead of lemmas.
   - **Flat sibling files** (`Foo.lean` + `FooBar.lean`) instead of `Foo/Basic.lean` + `Foo/Bar.lean`.
4. **Over-restricted hypotheses & fix-induced generality regressions (`generality`: 24 PRs; 13 newly failed in R2+):**
   - Specializing to `ℤ`, `ℝ`, `Field`, `Setoid`, or square Hermitian matrices when proofs hold over `CommRing`, `DivisionRing`, finite preorders, or rectangular matrices (`#61589`, `#61602`, `#61604`, `#61605`).
   - **Why 13 PRs newly failed in R2+:** extracting a helper lemma to fix `proof-quality`/`api-design` while copying the local file's stronger hypotheses (`[Fintype V]`, `ℝ`, `Connected`) onto the new helper!
5. **Unfactored, monolithic, & defeq-fragile proofs (`proof-quality`: 21 PRs):**
   - Copy-pasted sub-arguments across proofs or dead private helpers (`#61542` `Connected.false_of_triangle_aux`, `#62940`, `#62981`) — **20/29 instances**.
   - Undocumented `change`/`show` or accidental defeq (`rfl`, `exact id`, `trivial`, `.elim` through coercions like `MonoidHom`/`RelIso`/`algebraMap`) — **12/29 instances**.
   - Unsplit proofs > 50 code lines without structural comments (`#62940`, `#61604`) and brittle `rw`/`simp only` chains (`#61602`).
6. **Docstring overclaiming, drift, & citation errors (`documentation` 15 PRs + `attribution` 8 PRs):**
   - Docstrings claiming more than the theorem states (`#61826`, `#61837`, `#62940`, `#62981`), stale module docstrings after refactors (`#61673`, `#61837`, `#62093`), roadmap/PR notes leaked into module docstrings, wrong book titles (`#62940`), or omitted primary papers (`#62093`, `#62940`).
7. **Workflow & tooling bugs:**
   - Patching only the flagged rubric without re-auditing all 11 rubrics + Q1–Q5 over the new diff.
   - Pushing without full scratch `build` + `lint` + axiom `audit` (`lint: none` causes `ci-failed` churn).
   - Double-quoted `gh pr create --body "..."` / `gh pr comment --body "..."` stripping backticks.
   - Editing the PR description without replying on the thread (description edits alone do **not** trigger re-review!).

---

## 2. The Zero-Fix Tau Ceti PR Blueprint (5 Mandatory Gates)

Every new PR — and every fix round on an existing PR — **must** pass Phases 0 through 4 in order. Never skip a gate.

---

### Phase 0: Pre-Coding Recon Gate (Before Writing a Single Line of Lean)

Run these checks on an up-to-date `origin/main` checkout **before** designing or writing any Lean code:

1. **Sync `origin/main` and check open PRs for overlap (Q2):**
   ```bash
   git fetch origin main
   # Check open PRs in the same roadmap area and topic BEFORE writing line 1 to prevent duplicate helpers or flat-sibling conflicts:
   gh pr list --repo TauCetiProject/TauCeti --state open --limit 100 --label "roadmap/<Area>"
   gh pr list --repo TauCetiProject/TauCeti --state open --limit 100 --search "<topic keyword>"
   ```
2. **Search TauCeti `main` by *concept and formula*, not just name:**
   ```bash
   rg -n "<keyword|formula|type>" TauCeti/
   ```
   - Look for existing files in the target directory, existing definitions (e.g., `OrthogonalPolynomials`, `hoffmanPolynomial`, `IsRegularOfDegree`, `Isoperimetric`, `Sphere`), and sibling files.
   - **Flat-sibling rule (`placement.md`):** If adding `FooBar.lean` next to existing `Foo.lean` (where `Foo` names their shared subject), plan to `git mv Foo.lean Foo/Basic.lean` and create `Foo/Bar.lean` in the same PR (updating all imports, zero forwarding shims).
3. **Search Mathlib (`.lake/packages/mathlib`) for every planned definition, combinator, and helper:**
   ```bash
   rg -n "<lemma_pattern|def_name>" .lake/packages/mathlib/Mathlib/
   ```
   - Never hand-build `Fintype` / `DecidableEq` when `deriving Fintype` or a Mathlib combinator exists.
   - Never restate a Mathlib predicate ad hoc (e.g., use `SimpleGraph.IsRegularOfDegree`, not `(G.neighborSet v).ncard = d`).
4. **Verify primary mathematical citations upfront (`attribution.md`):**
   - Record the exact paper/textbook author(s), exact book/paper title, year, and theorem number before writing docstrings. Never guess a book title from memory.
   - Identify the exact `Roadmap: <CanonicalAreaName>` (or `none`) from `TauCetiRoadmap`.

---

### Phase 1: Architecture & API Design Gate (Design Signatures First)

Before writing proofs, design and review every declaration signature:

1. **Home & visibility triage for every single declaration:**
   - **Does it mention only Mathlib types and not depend on this file's roadmap topic?**
     -> It is **general infrastructure**. Place it **public** in its canonical earlier `TauCeti/` file (never hide it as `private` in a leaf file, and never leave it in the wrong namespace!).
   - **Is it a roadmap target, a definition, a characteristic lemma, or reusable by later roadmap stages?**
     -> **Public** in the topic file.
   - **Is it genuinely one-off plumbing for a single proof?**
     -> **`private`** in the topic file. Never export proof-only helpers!
2. **Namespace & dot-notation rule (`naming.md`):**
   - If a declaration's first explicit argument has an existing Lean or Mathlib type `Foo` (e.g., `SimpleGraph`, `Matrix`, `Finset`, `Set`, `Submodule`, `Polynomial`), put it in root `namespace Foo`, **NOT** inside `namespace TauCeti` -> `namespace Foo`.
   - Use standard Mathlib naming (conclusion outward, strength matching statement: no `_iff` for one direction, no `_eq` for `≤`).
3. **Complete characteristic API for every new `def` / `structure`:**
   - Keep bodies unexposed (no `@[expose]` unless consumers genuinely must unfold/compute).
   - Provide: intro/elim, `*_def`, `mem_*_iff`, `*_apply`, interaction with operations in scope, and universal property if applicable.
   - **Extensionality test (`api-design.md`):** If a bundled `structure` carries data unconstrained by its laws such that `@[ext]` cannot be derived from meaningful inputs, drop the free data and expose a canonical derived accessor instead.
   - Annotate normal-form lemmas with `@[simp]` and `grind`-driving lemmas with `@[grind]`.
   - Use `:= (rfl)` instead of `:= rfl` when you want to avoid exposing definitional equality downstream.
4. **Minimal hypotheses & natural generality (`generality.md` + Q3):**
   - For **every** declaration (public AND private, including newly extracted helpers!), inspect `#check @decl` and classify every hypothesis/instance into one of 4 states:
     1. **dropped** — statement holds without it (adapt proof if needed)
     2. **derived** — follows from other hypotheses (derive inside proof)
     3. **needed to state** — statement doesn't elaborate without it
     4. **kept** — statement is **false** without it (**write down the concrete counterexample immediately!**)
   - Never specialize to `ℤ`, `ℝ`, `Field`, `[Fintype V]`, `Connected`, or square matrices when the proof works at Mathlib's natural generality (`CommRing`, `DivisionRing`, `[Finite V]`, rectangular matrices, etc.).
   - Prove the general lemma first; derive special cases in 1–3 lines.

---

### Phase 2: Live Proof & Style Gate (Run Continuously While Writing)

Run the automated checker **continuously as you write each file and proof** (not just at the end) so structural, `reuse`, and `proof-quality` mistakes are caught and fixed in real time as they occur:

```bash
python3 /workspace/tauceti-pre-pr-check.py --base origin/main --pr-body /tmp/pr_body.md
```

**Hard rules enforced by `/workspace/tauceti-pre-pr-check.py` & Phase 2:**
- **<= 100 chars/line**, **<= 1500 lines/file**.
- **Zero** `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `maxHeartbeats`.
- **Proof length <= 50 code lines:** Any proof > 50 code lines must be split into natural intermediate lemmas (general -> public in canonical home; proof-specific -> `private`). If genuinely unsplittable, add clear structural comments *and* state the reason in Q5 (never claim "<= 50 lines" or "slightly over 50"!).
- **Zero dead code:** Delete every unused `private` helper or duplicate lemma.
- **Zero copy-pasted proof blocks:** Factor any argument repeated >= 2 times into a single shared lemma.
- **No undocumented `change` / `show` or accidental defeq:** Prefer explicit rewrite lemmas over `rfl`/`exact id`/`trivial`/`.elim` across coercions/wrappers. If `change`/`show` is unavoidable, add an inline comment explaining why.
- **Robust automation:** Prefer `grind`, `simp`, `omega` over long brittle `rw`/`simp only` chains.
- **Narrow imports:** Never `import Mathlib` or `import TauCeti`; remove unused imports.
- **Clean `variable` hygiene (Q4):** Use `omit [...] in` or split `section` blocks so no declaration picks up unused variables/instances.
- **[reuse] zero-consumer trivial `by simp` lemmas (new, WARN):** flags any added `theorem`/`lemma` whose whole proof is a single-line `by simp ...`/`by simpa ...`, not `@[simp]`/`@[grind]`/`*_def`, and whose short name has 0 references in the touched files or anywhere in the repo (`git grep -w`). Delete it (callers use `simp` directly) or justify it.
- **[proof-quality] repeated inline chains (new, WARN):** per touched file (comments stripped, multi-line calls included), normalizes whitespace in `simp [...]`, `simpa [...]`, `simp only [...]`, `simpa only [...]`, `rw [...]`, `rwa [...]` calls with >= 2 args and flags any identical call appearing >= 3 times. Extract a (private, dot-namespaced) helper lemma.
- **Q1–Q5 parsing accepts bold/underline markdown:** `- Q1 ...:`, `- **Q1 ...**:`, `- **Q1** ...:`, `- **Q1:** ...`, `- __Q1__ ...:` are all recognized; a leading `**` after the colon is stripped before checking the changed/checked/declined/n/a keyword.
- WARN lines are not hard errors, but treat every `[reuse]`/`[proof-quality]` WARN as a reviewer finding: fix or consciously justify before pushing.

---

### Phase 3: Mandatory 11-Rubric Self-Audit (1-to-1 with `TauCetiReview`)

Before running final CI, verify every single box against the actual `git diff origin/main...HEAD`:

| # | Rubric | Pass Criteria (Must Be 100% True) |
|---|---|---|
| 1 | **`correctness`** | Every definition captures the intended mathematical object (try to break it adversarially!); no vacuous hypotheses, no edge-case failures (empty, subsingleton, `0`, `⊥`), faithful to roadmap target. |
| 2 | **`scope`** | PR stays focused on its stated goal; no unrelated drive-by refactors or human-owned file edits. |
| 3 | **`placement`** | Every declaration lives in its canonical home (generic helpers in earlier `TauCeti/` files, not hidden in leaf files); no flat `Foo.lean`/`FooBar.lean` siblings; no unused or overly broad imports; no forwarding shims. |
| 4 | **`reuse`** | Zero duplicated Mathlib or TauCeti declarations/combinators/proof steps (public or private); zero compatibility aliases; zero in-diff proof clones. |
| 5 | **`generality`** | Every declaration (including newly extracted helpers!) sits at the natural Mathlib generality; no unused or overly strong hypotheses/typeclasses; general result proved before special cases. |
| 6 | **`api-design`** | Minimal public surface (no exported proof-only helpers); no general infrastructure hidden as `private`; bodies unexposed (no unnecessary `@[expose]`); complete characteristic API (`*_def`, `mem_*_iff`, `@[ext]`) with `@[simp]`/`@[grind]`. |
| 7 | **`naming`** | Names describe conclusions outward in Mathlib terminology; strength matches statement; dot-notation lemmas sit in the Mathlib type's root namespace (not `TauCeti.<Type>`); notation is minimal and `scoped`. |
| 8 | **`proof-quality`** | Robust automation (`grind`/`simp`/`omega`), no brittle `rw` chains, no undocumented `change`/`show` or accidental defeq across coercions, no dead helpers, no repeated proof blocks, every proof <= 50 code lines (or commented + justified). |
| 9 | **`documentation`** | Module docstring `/-! ... -/` on every substantive file; every public def/theorem documented honestly (describe result, not proof; never overclaim; exact match to statement & vertex counts); **zero** roadmap targets, layer numbers, or PR-process notes inside Lean files; updated after every refactor! |
| 10 | **`attribution`** | Primary paper/textbook/Mathlib-PR credited accurately (verified exact title, author, theorem number!) in BOTH code docstring and PR description; roadmap credited **only** in PR description (`Roadmap: ...`). |
| 11 | **`quality-pass`** | PR body has `Roadmap:` and all 5 `Q1`–`Q5` lines starting with `changed`/`checked`/`declined`/`n/a`; Q2 states exactly what was searched; Q3 covers **every added AND modified declaration (public + private)** with a concrete counterexample for every kept hypothesis (or `declined` if kept for another reason); Q5 matches actual code-line counts in the current diff. |

---

### Phase 3.5: Pre-Submission Adversarial 11-Rubric Semantic Self-Review (MANDATORY)

The script catches structure, not semantics. Before submitting, act as the hostile Tau Ceti judge.

**New PR (full pass):**
1. Fetch the live rubric files fresh (they change): `gh api repos/TauCetiProject/TauCetiReview/contents/rubrics`, then read every `rubrics/*.md`. Never rely on a cached summary.
2. Run ONE adversarial pass over the ENTIRE diff, rubric by rubric (all 11), listing every finding with file:line; fix all of them in one edit pass, then re-run the script and the module-only build.
3. Mandatory semantic checks the script cannot do:
   - **Q3 counterexamples verified mathematically:** for each dropped hypothesis, confirm the counterexample satisfies all *other* hypotheses and violates the conclusion. Lesson `#63055`: an invalid "two glued C₄" counterexample was rejected (correct: `K_{2,4}`), and a missing cover-hypothesis counterexample (Q3.1) was also flagged. Use `declined` for hypotheses kept for consistency.
   - **Reuse across the whole diff, not just flagged lines:** for every new lemma, grep Mathlib and TauCeti (`rg`/`git grep`, name and statement-shape searches) for an existing equivalent. Lesson `#63055`: fixing only flagged lines missed 5 more reuse sites across 6 files.
   - **Zero-consumer composites:** delete trivial `by simp` lemmas nobody uses. Lesson `#61280`: `SimpleGraph.encard_support_adjSpectralMeasure` (a `by simp` composite of existing simp lemmas) passed earlier rounds, then `reuse` flagged it.
   - **Repeated derivations:** scan each file for the same inline `simp`/`rw` derivation repeated. Lesson `#62093`: 11 repeated inline `simp` derivations (14 sites) in `RLabeling/Refine.lean` were flagged by `proof-quality`; fixed by extracting private `IsMaxSeries.length_eq` and `IsMaxSeries.grade_apply`.
   - Docstrings match exact statements; every `change`/`show` documented; typeclass facts are `instance`; new defs have `*_def := (rfl)`; Q1–Q5 accurate.
4. Assume pre-existing code in touched files WILL be re-judged: fresh judge passes flag old code earlier rounds accepted. Audit the whole touched file, not just your hunk.

**Targeted fix on an existing PR (focused pass):** run the structural script, then a focused semantic audit on the touched files and affected rubrics (the flagged ones plus `reuse`, `proof-quality`, `documentation`, and any Q1–Q5 lines your edit changes). Still one pass, one push.

### Phase 4: CI Verification & Safe Submission Gate

1. **Final enhanced verification & fast module-only CI check:**
   - Run one final end-to-end check identical to or stricter than all 11 Tau Ceti checks (Phase 2 script with 0 hard errors and every WARN resolved/justified + Phase 3.5 full 11-rubric semantic audit).
   - Push to a scratch branch `ci/<topic>` on your fork (`journeyseeker29-dotcom/TauCeti`) and run fast module-only `build.yml` on `journeyseeker29-dotcom/lean-check` (`-f ref=ci/<topic> -f modules="<changed modules>" -f audit="<Module> <decls>"`, omitting slow whole-package `lint` so Tau Ceti CI runs full-repo lint after push).
   - **Signature inspection (`#check @decl`):** Inspect `#check @decl` for every new or modified declaration (via `lean-check` / Lean elaboration) to catch auto-bound section `variable`s and hidden typeclass assumptions that aren't obvious from reading source (Q3/Q4).
   - Require **0 build errors and 0 audit failures** before opening or pushing to the upstream PR branch.
2. **Generate PR body from a file using a single-quoted heredoc (NEVER double-quoted `--body "..."`):**
   ```bash
   cat <<'EOF' > /tmp/pr_body.md
   Roadmap: <CanonicalAreaName or none>

   <Concise mathematical summary + exact roadmap file/target + verified references>

   Quality pass:
   - Q1 Mathlib duplicates: checked — <what you searched in Mathlib and confirmed absent / reused>.
   - Q2 Tau Ceti duplicates, on main and in open PRs: checked — looked for <exact identifiers/formulas/dirs> on main and in open PRs; no duplicates.
   - Q3 Hypotheses: changed — <list every added & modified public/private declaration: dropped/derived hypotheses, and a concrete counterexample for EVERY kept hypothesis; use 'declined' if any hypothesis is kept without a counterexample>.
   - Q4 Section variables: checked — inspected `#check @...` for all declarations; added `omit [...] in` where needed.
   - Q5 Proofs of at most 50 lines: checked — all added/modified proofs are <= 50 code lines (max <N> lines in `<decl>`).
   EOF

   # Validate PR body against actual diff before creating/updating PR:
   python3 /workspace/tauceti-pre-pr-check.py --base origin/main --pr-body /tmp/pr_body.md

   # Open PR using --body-file (guarantees zero backtick stripping):
   gh pr create --repo TauCetiProject/TauCeti --title "feat(<Dir>): <concise title>" --body-file /tmp/pr_body.md
   ```
3. **Mandatory Fix-Round Protocol (If a PR Ever Gets Changes Requested):**
   - Read **every** review thread across **all** rubrics before editing.
   - If two rubrics directly contradict each other, follow `AGENTS.md`: contest one thread with a direct link and verbatim quote of the conflicting finding instead of ping-ponging.
   - **Critical R2+ regression guard:** Whenever you extract a new helper lemma or move/modify an existing declaration to fix a finding, immediately run **Phase 1 (generality + placement + naming)** and **Phase 2 (`tauceti-pre-pr-check.py`)** on the *new* diff!
   - **Avoid rapid-fire GitHub event bursts:** Edit the PR description (`gh pr edit --body-file /tmp/pr_body.md`) **before** pushing, and stagger thread replies by a few seconds so Tau Ceti's `reconcile` workflow does not cancel itself under concurrency (lesson `#63055`).
   - **Update Q1–Q5 to match the final diff** (including every newly added, renamed, or modified declaration!), update the PR description via `gh pr edit --body-file /tmp/pr_body.md`, **AND** post the updated Quality pass block as a reply on the `quality-pass` thread (remember: editing the PR description alone does NOT trigger re-review!).
   - Verify on scratch `ci/fix-<pr>` with full build + lint + audit before pushing to the PR branch.

---

## Addendum (Dec 21, 2026 — Lessons from #63055 Round 5)
Always enforce these three extra checks in **Phase 3.5 (Adversarial 11-Rubric Audit)** and **every fix round**:
1. **`naming` semantic & mirror audit:** Check every public name for (a) domain-term collisions (e.g. `bridge` means cut-edge in graph theory), (b) Mathlib word conventions (`pair` rather than `two`), and (c) full Mathlib mirror patterns (do not drop parts of the name of the Mathlib lemma being mirrored).
2. **`documentation` signature-exact diff:** After ANY statement edit or generalization, re-read every docstring word-for-word against the final Lean signature—never claim more than the conclusion delivers, and never leave stale or wrong hypotheses in prose.
3. **`proof-quality` no silent definitional unfolding + regression guard:** Never rely on undocumented definitional unfolding (`exact h` across a `def`/subgroup-action/subtype wrapper); make the unfolding explicit with `rw`/`simp` (e.g. `Subgroup.mk_smul`, `MulAction.toPermHom_apply`) or a short comment. On any fix round that rewrites a proof, re-check all previously fixed findings on that declaration so an old issue is never reintroduced.

## Local Toolkit (Dec 21, 2026) — single source of truth
- **Cache:** `/workspace/tauceti/TauCeti/.lake` -> `/home/box/lean-cache/TauCeti-lake` (on `/`, outside /workspace). Toolchain from `lean-toolchain` (now `leanprover/lean4:v4.38.0-rc2`). Refresh after a Mathlib bump: `cd /workspace/tauceti/TauCeti && git fetch origin && git checkout --detach origin/main && lake exe cache get`.
- **TauCeti's own cache** (`lake cache get --package=TauCeti`) currently returns "no outputs found in 100 revisions" for main; files importing other TauCeti modules need `lake build <ImportedModule>` once (results stay in the shared cache).
- **New worktree:** `/workspace/tauceti-worktree.sh /workspace/tauceti-pr-fixes/pr-<N> ci/fix-<N> [base]` (worktree + .lake symlink, zero copy). Manual: `ln -sfn /home/box/lean-cache/TauCeti-lake <worktree>/.lake`.
- **Live loop (one command):** `python3 /workspace/tauceti-pre-pr-check.py --base <merge-base> --lean [files...] [--pr-body body.md]` — runs lake env lean on changed (or given) files (warnings = hard errors; auto-symlinks .lake), then the rubric checker. ~2–3 s for a Mathlib-only file.
- **Checker proof-quality additions:** undocumented change/show anywhere on a line (incl. inline (by change …)) unless a -- comment is on that or the preceding line; WARN on any touched proof >= 40 code lines with zero -- comments.
- **11-rubric audit checklist (every round):** typeclass facts as instance; each new def has *_def := (rfl); @[simp] simpNF-safe; no under/over-exposed private; dot-notation namespaces; no unused imports; reuse (grep Mathlib/TauCeti, strip unused by-simp lemmas, factor repeated simp/rw chains); proofs <= 50 lines and commented; no undocumented change/show/exact-h definitional unfolding; naming (domain-term collisions e.g. bridge, Mathlib words pair not two, full Mathlib mirror patterns); docstrings word-for-word vs final signature (no overclaiming/stale hypotheses); Q1–Q5 accurate (declined allowed), every Q3 counterexample verified; never reintroduce a previously fixed finding.
