# Tau Ceti Official Guidelines, CI & Review Rubric Audit Cheat-Sheet

Audited directly against `TauCetiProject/TauCeti` (`origin/main`), `TauCetiProject/TauCetiTools` (`main`), and `TauCetiProject/TauCetiReview` (`main`).

---

## 1. Official CI Checks Now Wired Directly into `/workspace/tauceti-pre-pr-check.py`

All fast source checks run on every invocation (~1.5s); all compiled/Lean checks run under `--lean`.

### Always-on (`run_official_source_checks` + `check_bors_staging`):
1. **`check_source_options.py`**: Rejects all `set_option` (except column-0 whole-line `set_option doc.verso true`), `meta`/`unsafe`, elaborators, `run_cmd`/`run_elab`/`run_tac`/`run_meta`/`by_elab`/`#eval`, nonlocal macros, heartbeat-measurement syntax (`guard_min_heartbeats`, `#count_heartbeats`), and double-quoted comments near guarded tokens.
2. **`long_lines.py`**: Enforces `<= 100` chars per line (with Tau Ceti's exact Verso docstring exceptions for sole roles/formulas/URLs/table rows).
3. **`verso_docstrings.py`**: Catches Verso docstring mistakes that compile but render wrongly (`$x$`, `<https://...>`, pipe tables outside ```table```, `**x**`, `*x*`).
4. **`ci_git.pr_guards`**: Enforces exact CI diff caps (`<= 3000` added lines, `<= 2000` removed lines, `<= 2000` files, `<= 1250` lines per new `.lean` file, `<= 1500` for existing), UTF-8 text without NUL/control characters, mode `100644` non-executable `.lean` files, no LFS/submodules, and path scope (`TauCeti/`, `lake-manifest.json`, `lean-toolchain`, `docbuild/docs/references.bib`).
5. **Import-boundary, symlinks, `deprecated_module`, `{cite}` bib keys**: Rejects symlinks, `import TauCetiRoadmap`/`TauCetiReview`, `deprecated_module`, and `{cite "key"}` missing from `docbuild/docs/references.bib`.
6. **`check-expired-mathlib-shims.py`**: Validates `TauCeti/mathlib-shims.json` when the manifest or Lake pins are touched.
7. **`bors-staging` guard** (with `--self-pr <N>`): Hard-fails if the PR has the `bors-staging` label (never push to a PR in staging).

### Under `--lean` (`run_lean_env_lint` + `run_official_lean_checks`):
8. **`local_lint.py`**: All 13 Tau Ceti environment linters + docscan (`unusedArguments`, `docBlame`, `simpNF`, `simpComm`, `unusedHavesSuffices`, `defsWithUnderscore`, `dupNamespace`, `synTaut`, `structureInType`, `{forward_lean}`, etc.).
9. **`HeaderStyle.lean`**: Official copyright / Authors header check.
10. **`ImportHeaders.lean`**: Official dual Lean + Lake import header parser (`module` header required, no `meta import`, no direct `Lean`/`Lake`/`Mathlib.Lean` imports, parser agreement, local imports exist).
11. **`ModuleSystem.lean --modules`**: Verifies compiled `.olean` has `isModule = true`.
12. **`local_axioms.py --modules`**: Verifies every compiled declaration depends ONLY on `propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`, `native_decide`, custom axioms, or transitive bad axioms).
13. **`lint-dot-notation.py --only-modules`**: Enforces Mathlib type namespaces stay at root (not nested under `namespace TauCeti`) when `/home/box/lean-cache/dot-notation-context.json` is present.

### CI-only checks to be aware of:
- **Performance gate (`docs/ci-performance-gate.md`)**: 3000s wall limit per module; new files must build in `<= 150` CPU-seconds; modified files must not regress by both `1.5x` base and `+30` CPU-seconds.
- **Full duplicate declaration ownership (`Axioms.lean --duplicates-only`)**: Rejects any declaration name owned by two modules when at least one is in `TauCeti`.
- **`lake exe lint-style`**: Full Mathlib text-style linter suite.

---

## 2. PR, Roadmap, Stacking & Policy Rules

- **`Roadmap: <CanonicalAreaName>` (or `Roadmap: none`)**: Exact canonical directory name. Never cite a second `<Area>/README.md`, `Suggested.lean`, or `TauCetiRoadmap/<Area>` in the body unless listed on a `Consumer roadmap:` line (otherwise `roadmap_label.py` assigns `roadmap/Unknown`).
- **No stacking (`stack-policy.md`)**: Every PR must branch directly off `origin/main` with zero unmerged commits/patches from another open PR (even drafts or `keep/hold/human` PRs).
- **No backwards compatibility (`AGENTS.md`)**: Never add compatibility aliases, wrapper declarations, forwarding import modules, `deprecated_module`, or duplicate theorem names. When moving/renaming, update all in-repo uses and delete the old surface in the same PR.
- **Never touch human-owned paths** (`scripts/`, `.github/`, `lakefile.toml`) in AI PRs; never push to a PR with `bors-staging`; never `--admin`-merge.
- **Verso docstrings (`docs/verso-docstrings.md`)**: Only when a module opts in via column-0 `set_option doc.verso true`: every code span needs a role (`{name}`, `{lean}`, `{forward}`, `{forward_lean}`, `{tactic}`, `{module}`, `{lit}`); maths is `$`x^2` ` / `$$`...` `; emphasis is `_italic_` and `*bold*`.
- **Conflicting review findings (`AGENTS.md`)**: If two review threads contradict each other, do NOT silently flip-flop — contest one thread, link the conflicting thread, and quote both rubrics/rounds.

---

## 3. Non-Mechanical `TauCetiReview` Rubric Rules (Manual Self-Audit Required)

1. **`correctness` (can `block`)**:
   - Check quantifiers, implication directions, edge cases (empty, zero, degenerate, char `p`).
   - **No unexercised predicates**: every new `Prop`-valued `def` / `class` / hypothesis structure MUST have either a consuming theorem or a nontrivial witness in the same PR (or already on `main`).
   - No `True` placeholders or moving theorem content into structure fields/hypotheses.
   - **Roadmap corrections**: if departing from a wrong roadmap statement, include `### Roadmap report` + `tauceti-roadmap-report:v1` marker with a real counterexample.
   - **Target coverage**: if the PR doesn't finish the entire roadmap unit's obligation, mark the target marker `"partial":true`.
2. **`scope` (can `block`)**:
   - One topic per PR (don't bundle opportunistic refactors with new math, except `placement.md` sibling-directory moves).
   - New math must have a real, proximate path to a named roadmap target (not "might be useful" or satellite accumulation that doesn't advance the target). Refactors of already-merged code are always in scope.
3. **`reuse` (can `block`)**:
   - Grep Mathlib AND `TauCeti/` (and open PRs) by **defining formula**, not just name, including for `private` helpers.
   - Use Mathlib combinators (e.g., `Finsupp.ofSupportFinite`) instead of raw plumbing.
   - No `∧`-bundles of existing lemmas or composite lemmas already proved by `@[simp]`.
4. **`api-design` (`request_changes`)**:
   - **Under-exposure**: general infrastructure mentioning only Mathlib types must be relocated to its canonical home and made **public**, never hidden as `private`.
   - **No `@[expose]` as a substitute for API**: keep bodies hidden, use `:= (rfl)` instead of `:= rfl` to avoid accidental defeq reliance, and supply characteristic lemmas (`*_def`, `*_apply`, `mem_*_iff`, intro/elim, universal property).
   - **Extensionality**: bundled definitions must carry no unconstrained free data — `@[ext]` must hold from agreement on the inputs the operations/laws actually use.
   - Annotate normal-form lemmas with `@[simp]` and `grind`-driving lemmas with `@[grind]` (without looping).
5. **`generality` (`request_changes`)**:
   - Prove the general result first and derive special cases (no duplicated special-case proofs).
   - Drop unused/derivable hypotheses and weaken typeclasses to the natural Mathlib level; don't add unused speculative parameters.
6. **`naming` (`request_changes`)**:
   - Name describes conclusion outward in Mathlib terminology; match adjacent declarations.
   - Never overstate strength (`*_iff` with one direction, `*_eq` proving `≤`).
   - Dot-notation declarations on Lean/Mathlib types go in that type's root namespace, NOT `TauCeti.<Type>`.
   - Notation must be minimal and `scoped`.
7. **`placement` (`request_changes`)**:
   - **Flat siblings rule (`structure_nudge.py`)**: if a new file creates `Foo.lean` + `FooBar.lean` (or two `Foo*.lean` files sharing a subject CamelCase prefix) in one directory, move them into `Foo/Basic.lean` (or `Foo/Defs.lean`) + `Foo/Bar.lean` in the same PR.
   - `private` is NOT a substitute for correct placement.
   - No roadmap-specific lemmas in generic files; no unused or broad `import Mathlib`.
8. **`proof-quality` (`request_changes`)**:
   - Prefer `grind`/`simp`/`omega` over brittle order-sensitive named-lemma rewrite chains.
   - **Undocumented defeq**: `change`/`show` hiding definitional unfolding or accidental defeq across wrappers/coercions needs a comment or explicit lemma.
   - Factor repeated multi-line reasoning (even 2 copies) into helper lemmas; keep proofs `<= 50` lines (or comment global structure if unsplittable).
9. **`documentation` (`request_changes`)**:
   - Every substantive new file needs a module docstring explaining the mathematics ("what & why").
   - **No process prose in code**: roadmap targets, layer numbers, PR numbers, and upstream coordination status belong ONLY in the PR description, NEVER in module/declaration docstrings.
   - Never overclaim beyond the exact Lean signature.
10. **`attribution` (can `block`)**:
    - Credit formal sources (vendored Mathlib PRs, adapted formalizations) AND informal sources (papers, textbooks, blueprints, Zulip) in the code itself — not just in the PR description.
    - Do NOT credit `TauCetiRoadmap` inside Lean files (only in the PR description's `Roadmap:` line).
11. **`quality-pass` (`request_changes`)**:
    - Include `Quality pass:` Q1–Q5 (copied from `.github/pull_request_template.md`), each starting with `changed`, `checked`, `declined`, or `n/a` + 1–2 sentence note.
    - **Q2** must state what was searched for.
    - **Q3** must list dropped/derived hypotheses AND give a concrete counterexample for every kept hypothesis (if kept for another reason, line must start with `declined`).
    - **Q5** must match actual `> 50`L proofs in the current diff.
    - Re-run and update the block after review-fix commits, and reply on the `quality-pass` thread (description edits alone do not trigger re-review).
