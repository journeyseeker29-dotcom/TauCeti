#!/usr/bin/env python3
"""
tauceti-pre-pr-check.py — Automated Pre-PR Quality & Rubric Audit for TauCetiProject/TauCeti.

Run from inside any TauCeti git worktree before pushing to a PR or scratch CI branch:
    python3 /workspace/tauceti-pre-pr-check.py --base origin/main [--pr-body path/to/pr_body.md]

Checks (read-only; exits 0 if zero hard errors, 1 if any hard error is found):
  1. Hard Lean hygiene: line length <= 100, file length <= 1500, no sorry/admit/axiom/
     native_decide/set_option/maxHeartbeats/unjustified @[expose].
  2. Imports & placement: no broad 'import Mathlib'/'import TauCeti', no duplicate imports,
     unused-import heuristic on added imports, flat sibling file detector.
  3. Proof quality: exact proof length (> 50 code lines flagged), hard-error on undocumented
     'change' or wrapper-crossing 'show' in added lines, warn on bare ':= rfl' in public
     theorems/lemmas (suggesting ':= (rfl)'), dead private code detector.
  4. API design: typeclass-valued public theorem/lemma detector (should be 'instance'),
     new public def/structure/abbrev characteristic-API & @[simp]/@[grind]/@[ext] check,
     hard-error on @[simp] lemmas with bare-variable LHS head (simpNF trap), under-exposed
     private helper check (referencing no local defs).
  5. Namespace & naming: hard-error on 'namespace <MathlibType>' inside 'namespace TauCeti',
     dot-notation namespace check comparing first main argument type against enclosing namespace.
  6. Documentation: hard-error on missing '/-! ... -/' module docstring, forbidden roadmap/
     PR-process mentions, missing '/-- ... -/' docstrings on newly added public defs/structures/
     classes/abbrevs/inductives and main theorems, warning on non-obvious instances lacking docs.
  7. Declaration inventory & PR body validation (--pr-body): concise inventory of added/modified
     declarations (public & private), exact max proof length, Roadmap line, unbalanced backticks,
     Q1-Q5 prefixes, Q2 concrete search terms, Q3 counterexample check (with declined guidance),
     and Q5 exact max proof length sync.
"""

from __future__ import annotations
import argparse
import re
import subprocess
import sys
from pathlib import Path

DECL_RE = re.compile(
    r"^(?P<mods>(?:(?:private|protected|noncomputable|unsafe|partial|scoped|local)\s+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|opaque|structure|class|inductive|instance)\b"
    r"(?:\s+(?P<name>[A-Za-z_][A-Za-z0-9_'.]*))?"
)

FORBIDDEN_PATTERNS = [
    (re.compile(r"\bsorry\b"), "forbidden 'sorry'"),
    (re.compile(r"\badmit\b"), "forbidden 'admit'"),
    (re.compile(r"^\s*axiom\b"), "forbidden 'axiom'"),
    (re.compile(r"\bnative_decide\b"), "forbidden 'native_decide'"),
    (re.compile(r"^\s*set_option\b"), "forbidden 'set_option' (remove or justify)"),
    (re.compile(r"\bmaxHeartbeats\b"), "forbidden 'maxHeartbeats'"),
]

MATHLIB_TYPES = {
    "SimpleGraph", "Matrix", "Finset", "Set", "Finsupp", "Polynomial", "MvPolynomial",
    "Submodule", "LinearMap", "Equiv", "RelIso", "OrderIso", "MonoidHom", "AddMonoidHom",
    "MulEquiv", "Setoid", "List", "Nat", "Int", "Real", "Complex", "Fin", "Sym2",
    "EuclideanSpace", "InnerProductSpace", "Measure", "Filter", "Topology",
    "RelSeries", "LTSeries", "Walk", "OrderDual", "WithTop", "WithBot", "Subgraph",
    "Lp", "ContinuousLinearMap", "NNReal", "ENNReal", "EReal", "BorelSpace", "MetricSpace",
}

# Ordered longest/most-specific first for dot-notation matching
STRUCTURED_TYPES = [
    ("SimpleGraph.Walk.IsPath", "Walk.IsPath"),
    ("SimpleGraph.Walk.IsCycle", "Walk.IsCycle"),
    ("SimpleGraph.IsVertexConnected", "SimpleGraph.IsVertexConnected"),
    ("SimpleGraph.IsVertexTransitive", "SimpleGraph.IsVertexTransitive"),
    ("SimpleGraph.Preconnected", "SimpleGraph.Preconnected"),
    ("SimpleGraph.Connected", "SimpleGraph.Connected"),
    ("SimpleGraph.Subgraph", "SimpleGraph.Subgraph"),
    ("SimpleGraph.Iso", "SimpleGraph.Iso"),
    ("SimpleGraph.Walk", "SimpleGraph.Walk"),
    ("Walk.IsPath", "Walk.IsPath"),
    ("Walk.IsCycle", "Walk.IsCycle"),
    ("RelSeries", "RelSeries"),
    ("LTSeries", "LTSeries"),
    ("Walk", "Walk"),
    ("Sym2", "Sym2"),
    ("Measure", "Measure"),
    ("OrderDual", "OrderDual"),
    ("WithTop", "WithTop"),
    ("WithBot", "WithBot"),
    ("Subgraph", "Subgraph"),
]

DOT_TYPE_MAP = {
    "IsPath": "Walk.IsPath",
    "IsCycle": "Walk.IsCycle",
    "Walk": "SimpleGraph.Walk",
    "Connected": "SimpleGraph.Connected",
    "Preconnected": "SimpleGraph.Preconnected",
    "IsVertexConnected": "SimpleGraph.IsVertexConnected",
    "IsVertexTransitive": "SimpleGraph.IsVertexTransitive",
    "Subgraph": "SimpleGraph.Subgraph",
    "Iso": "SimpleGraph.Iso",
}

# Typeclasses that should almost always be declared as 'instance', not 'theorem'/'lemma'
STRONG_TYPECLASSES = {
    "Finite", "Fintype", "Countable", "Subsingleton", "Unique", "Inhabited",
    "MeasurableSpace", "TopologicalSpace", "Decidable", "DecidableEq",
    "DecidablePred", "DecidableRel", "IsProbabilityMeasure", "IsFiniteMeasure",
    "IsFiniteMeasureOnCompacts", "SigmaFinite", "IsOpenPosMeasure", "NeZero",
    "Nontrivial", "Module", "LinearOrder", "PartialOrder", "Preorder",
    "OrderBot", "OrderTop", "BoundedOrder", "Lattice", "DistribLattice",
    "GradeOrder", "GradeMinOrder", "Group", "CommGroup", "Ring", "CommRing",
    "Field", "Semiring", "AddCommGroup", "AddCommMonoid", "Monoid", "CommMonoid",
    "IsSymm", "IsRefl", "IsTrans", "IsAntisymm", "IsIrrefl", "IsAsymm", "IsTotal",
    "WellFoundedRelation",
}

# Predicates/classes that are frequently legitimate theorem conclusions
SOFT_TYPECLASSES = {
    "Nonempty", "Continuous", "Measurable", "AEMeasurable", "Integrable",
    "Differentiable", "Summable", "IsCompact", "IsClosed", "IsOpen",
    "ConnectedSpace", "CompactSpace",
}

WRAPPER_SHOW_RE = re.compile(
    r"\b(?:toDual|ofDual|OrderDual|WithTop|WithBot|toFun|invFun|Subtype|"
    r"Sym2|ULift|PLift|MulOpposite|AddOpposite|Equiv|RelIso|OrderIso|SetLike)\b"
)

GENERIC_IMPORT_TAILS = {
    "Basic", "Defs", "Lemmas", "Instances", "Notation", "Attr", "Init",
    "Tactic", "Order", "Graph", "Simple", "Theory", "Data", "Algebra",
    "Analysis", "Topology", "Measure", "Combinatorics", "Mathlib", "TauCeti",
}

AUX_THEOREM_SUFFIXES = (
    "_def", "_apply", "_iff", "_eq", "_rfl", "_zero", "_one",
    "_empty", "_singleton", "_univ", "_mem", "_coe", "_mk",
)

SIMP_CHAR_SUFFIXES = (
    "_eq_zero_iff", "_eq_one_iff", "_eq_top_iff", "_eq_bot_iff",
    "_eq_empty_iff", "_mem_empty", "_zero", "_empty",
)

PROP_HYP_OP_RE = re.compile(
    r"(?:(?<!:)=|≠|≤|<|≥|>|∈|∉|⊆|⊂|∧|∨|↔|¬|∀|∃|=ᵐ|≤ᵐ)"
)
PROP_HYP_PRED_RE = re.compile(
    r"\b(?:Is[A-Z]\w*|Has[A-Z]\w*|Mem[A-Z]\w*|MemLp|Integrable|LocallyIntegrable|"
    r"Measurable|AEMeasurable|AEStronglyMeasurable|StronglyMeasurable|"
    r"Continuous|Differentiable|ContDiff|Summable|Tendsto|Eventually|"
    r"Disjoint|Pairwise|Injective|Surjective|Bijective|Monotone|Antitone|"
    r"AntitoneOn|MonotoneOn|Convex|Finite|Nonempty|Even|Odd|Prime|Irreducible|"
    r"Fact|NeZero)\b"
)
_TARGET_MARKER_RE = re.compile(r"<!--tauceti-target:v1 (\{[^}]*\})-->")


BACKTICK = chr(96)
TRIPLE_BACKTICK = BACKTICK * 3


def run_git(args: list[str], cwd: Path) -> str:
    return subprocess.check_output(["git", *args], cwd=cwd, text=True).strip()


def get_changed_lean_files(base: str, cwd: Path) -> list[Path]:
    seen: set[str] = set()
    for args in (
        ["diff", "--name-only", "--diff-filter=AM", f"{base}...HEAD"],
        ["diff", "--cached", "--name-only", "--diff-filter=AM"],
        ["diff", "--name-only", "--diff-filter=AM"],
        ["ls-files", "--others", "--exclude-standard", "--", "*.lean"],
    ):
        try:
            out = run_git(args, cwd)
        except subprocess.CalledProcessError:
            continue
        for line in out.splitlines():
            line = line.strip()
            if line.endswith(".lean") and (cwd / line).is_file():
                seen.add(line)
    return [cwd / rel for rel in sorted(seen)]


def get_added_lines(base: str, rel: str, cwd: Path) -> set[int]:
    # Diff the merge-base against the WORKING TREE (not HEAD): uncommitted edits to an existing
    # file must count as added lines, otherwise an empty set makes every declaration in that
    # file look "touched" and pre-existing main code trips hard checks (class: diff-scope).
    try:
        mb = run_git(["merge-base", base, "HEAD"], cwd).strip()
        diff = run_git(["diff", "-U0", mb, "--", rel], cwd)
    except subprocess.CalledProcessError:
        return set()
    added: set[int] = set()
    for line in diff.splitlines():
        m = re.match(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@", line)
        if m:
            start = int(m.group(1))
            count = int(m.group(2)) if m.group(2) is not None else 1
            if count > 0:
                added.update(range(start, start + count))
    return added


def strip_line_comment(line: str) -> str:
    idx = line.find("--")
    return line[:idx] if idx != -1 else line


def strip_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    return "\n".join(strip_line_comment(l) for l in text.splitlines())


def extract_attrs_and_docstring(lines: list[str], start_idx: int) -> tuple[list[str], bool]:
    """Scan upwards from declaration start to collect @[...] attributes and detect /-- ... -/."""
    attrs: list[str] = []
    has_doc = False
    i = start_idx - 1
    in_block = False

    while i >= 0:
        s = lines[i].strip()
        if in_block:
            if "/--" in s:
                has_doc = True
                in_block = False
                break
            if "/-" in s:
                in_block = False
            i -= 1
            continue

        if not s:
            i -= 1
            continue
        if s.startswith("--"):
            i -= 1
            continue
        if s.startswith("@["):
            attrs.append(s)
            i -= 1
            continue
        if s.endswith("-/"):
            if "/--" in s:
                has_doc = True
                break
            if "/-" in s:
                i -= 1
                continue
            in_block = True
            i -= 1
            continue
        break

    return attrs, has_doc


def extract_header_and_parts(block: list[str], kind: str, name: str) -> dict:
    """Extract declaration header, binder names, first main arg type, and return type."""
    clean_lines: list[str] = []
    in_c = False
    for bl in block:
        s = bl.strip()
        if s.startswith("/-"):
            in_c = True
        if in_c:
            if "-/" in s:
                in_c = False
            continue
        clean_lines.append(strip_line_comment(bl))

    full_code = "\n".join(clean_lines)

    # Split header from body at top-level ':=' or 'where'
    depth = 0
    header_end = len(full_code)
    i = 0
    n = len(full_code)
    while i < n:
        ch = full_code[i]
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth = max(0, depth - 1)
        elif depth == 0:
            if full_code[i:i + 2] == ":=":
                header_end = i
                break
            if full_code[i:i + 5] == "where" and (i == 0 or not full_code[i - 1].isalnum()) and (
                i + 5 == n or not full_code[i + 5].isalnum()
            ):
                header_end = i
                break
        i += 1

    header = full_code[:header_end]
    body = full_code[header_end:]

    m_head = DECL_RE.match(header)
    after_name_pos = m_head.end() if m_head else 0
    sig = header[after_name_pos:]

    # Find top-level ':' separating binders from return type
    depth = 0
    colon_pos = -1
    j = 0
    sn = len(sig)
    while j < sn:
        ch = sig[j]
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":" and sig[j:j + 2] != ":=":
            colon_pos = j
            break
        j += 1

    binders_str = sig[:colon_pos] if colon_pos != -1 else sig
    ret_type = sig[colon_pos + 1:].strip() if colon_pos != -1 else ""

    # Parse top-level binder groups for variable names and first main explicit arg type
    binder_vars: set[str] = set()
    first_explicit_type = ""
    first_implicit_type = ""
    j = 0
    bn = len(binders_str)
    while j < bn:
        ch = binders_str[j]
        if ch in "([{⦃":
            close_ch = {"(": ")", "[": "]", "{": "}", "⦃": "⦄"}[ch]
            start_b = j + 1
            d = 1
            j += 1
            while j < bn and d > 0:
                if binders_str[j] == ch:
                    d += 1
                elif binders_str[j] == close_ch:
                    d -= 1
                j += 1
            group = binders_str[start_b:j - 1].strip()
            if ":" in group:
                lhs_b, rhs_b = group.split(":", 1)
                rhs_b = rhs_b.strip()
                for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", lhs_b):
                    binder_vars.add(tok)
                if ch == "(" and not first_explicit_type:
                    first_explicit_type = rhs_b
                elif ch in "{⦃" and not first_implicit_type:
                    if not re.match(r"^(?:Type|Sort|Prop)\b", rhs_b):
                        first_implicit_type = rhs_b
            else:
                if ch in "({⦃":
                    for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", group):
                        binder_vars.add(tok)
        else:
            j += 1

    for m_fa in re.finditer(r"∀\s*([^,:.]+)", ret_type):
        for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", m_fa.group(1)):
            if tok not in ("Type", "Prop", "Sort"):
                binder_vars.add(tok)

    return {
        "header": header,
        "body": body,
        "ret_type": ret_type,
        "binder_vars": binder_vars,
        "first_main_arg_type": first_explicit_type or first_implicit_type,
    }


def final_consequent(type_expr: str) -> str:
    """Strip leading top-level ∀ ..., and split on top-level → to get the final conclusion."""
    expr = type_expr.strip()
    while expr.startswith("(") and expr.endswith(")"):
        d = 0
        wraps = True
        for idx, ch in enumerate(expr):
            if ch == "(":
                d += 1
            elif ch == ")":
                d -= 1
                if d == 0 and idx < len(expr) - 1:
                    wraps = False
                    break
        if wraps:
            expr = expr[1:-1].strip()
        else:
            break

    changed = True
    while changed:
        changed = False
        if expr.startswith("∀") or expr.startswith("forall "):
            d = 0
            for idx, ch in enumerate(expr):
                if ch in "([{⦃":
                    d += 1
                elif ch in ")]}⦄":
                    d = max(0, d - 1)
                elif d == 0 and ch == ",":
                    expr = expr[idx + 1:].strip()
                    changed = True
                    break

    d = 0
    last_arrow = -1
    i = 0
    while i < len(expr):
        ch = expr[i]
        if ch in "([{⦃":
            d += 1
        elif ch in ")]}⦄":
            d = max(0, d - 1)
        elif d == 0:
            if ch == "→":
                last_arrow = i + 1
            elif expr[i:i + 2] == "->":
                last_arrow = i + 2
                i += 1
        i += 1
    if last_arrow != -1:
        expr = expr[last_arrow:].strip()
    return expr


def extract_type_head(expr: str) -> str:
    expr = expr.lstrip("(").strip()
    m = re.match(r"([A-Za-z_][A-Za-z0-9_'.]*)", expr)
    return m.group(1) if m else ""


def extract_simp_lhs_head(ret_type: str) -> str:
    """If final consequent of ret_type is 'LHS = RHS' or 'LHS ↔ RHS', return LHS head identifier."""
    cons = final_consequent(ret_type)
    d = 0
    split_pos = -1
    for i, ch in enumerate(cons):
        if ch in "([{⦃":
            d += 1
        elif ch in ")]}⦄":
            d = max(0, d - 1)
        elif d == 0 and ch in ("=", "↔"):
            split_pos = i
            break
    if split_pos == -1:
        return ""
    lhs = cons[:split_pos].strip()
    while lhs.startswith("("):
        lhs = lhs[1:].strip()
    m = re.match(r"([A-Za-z_][A-Za-z0-9_']*)\b", lhs)
    if not m:
        return ""
    end = m.end()
    if end < len(lhs) and lhs[end] == ".":
        return ""
    # If followed by an infix operator (e.g. `x ∈ s`, `x ≤ y`, `a + b`), the head is the operator, not the variable.
    rest = lhs[end:].lstrip()
    if rest and rest[0] in "∈∉≤≥<>⊆⊂⊇⊃≠+-*/^∪∩∘•∧∨∣⋖⋗≃≈×⊕⊗⁻¹":
        return ""
    return m.group(1)


def _split_top_level_op(expr: str, op: str) -> tuple[str, str] | None:
    """Split expr on the first top-level occurrence of op (depth 0)."""
    depth = 0
    n = len(expr)
    k = len(op)
    i = 0
    while i <= n - k:
        ch = expr[i]
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth = max(0, depth - 1)
        elif depth == 0 and expr[i:i + k] == op:
            if op == "=":
                prev = expr[i - 1] if i > 0 else ""
                nxt = expr[i + 1] if i + 1 < n else ""
                if prev in (":", "!", "<", ">", "=") or nxt in ("=", ">", "ᵐ"):
                    i += 1
                    continue
            return expr[:i].strip(), expr[i + k:].strip()
        i += 1
    return None


def _has_top_level_arrow(expr: str) -> bool:
    """Return True if expr has a top-level implication arrow -> or unicode arrow (excluding hom arrows)."""
    depth = 0
    n = len(expr)
    i = 0
    while i < n:
        ch = expr[i]
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth = max(0, depth - 1)
        elif depth == 0:
            if ch == "→":
                nxt = expr[i + 1] if i + 1 < n else ""
                if nxt not in ("L", "ₗ", "+", "*", "ₘ", "ᵇ", "ᵃ", "p", "g", "o", "ₛ", "c"):
                    return True
            elif expr[i:i + 2] == "->":
                return True
        i += 1
    return False


def _is_prop_binder_type(rhs_b: str) -> bool:
    """Heuristic: return True if a binder type looks like a Prop hypothesis."""
    if PROP_HYP_OP_RE.search(rhs_b):
        return True
    if PROP_HYP_PRED_RE.search(rhs_b):
        return True
    return False


def _header_has_prop_hypothesis(header: str) -> bool:
    """Return True if any non-typeclass binder in header is a Prop hypothesis."""
    m_head = DECL_RE.match(header)
    after_name = header[m_head.end():] if m_head else header
    depth = 0
    colon_pos = -1
    for j, ch in enumerate(after_name):
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":" and after_name[j:j + 2] != ":=":
            colon_pos = j
            break
    binders_str = after_name[:colon_pos] if colon_pos != -1 else after_name

    j = 0
    bn = len(binders_str)
    while j < bn:
        ch = binders_str[j]
        if ch in "([{⦃":
            close_ch = {"(": ")", "[": "]", "{": "}", "⦃": "⦄"}[ch]
            start_b = j + 1
            d = 1
            j += 1
            while j < bn and d > 0:
                if binders_str[j] == ch:
                    d += 1
                elif binders_str[j] == close_ch:
                    d -= 1
                j += 1
            if ch == "[":
                continue
            group = binders_str[start_b:j - 1].strip()
            if ":" in group:
                _, rhs_b = group.split(":", 1)
                if _is_prop_binder_type(rhs_b.strip()):
                    return True
        else:
            j += 1
    return False


def check_missing_simp_iff(d: dict, lines: list[str], rel: str) -> str | None:
    """[api-design/missing-simp-iff] HARD: unconditional characterizing iff or = lemma matching
    classic Mathlib @[simp] shapes must carry @[simp] (unless marked '-- nolint: simp')."""
    if d["private"] or not d["is_touched"] or d["kind"] not in ("theorem", "lemma"):
        return None
    if re.search(r"\bsimp\b", d["attrs"]):
        return None
    short_name = d["name"].split(".")[-1]
    if not short_name.endswith(SIMP_CHAR_SUFFIXES) or "_of_" in short_name:
        return None

    ctx = "\n".join(lines[max(0, d["line"] - 5): min(len(lines), d["line"] + 1)])
    if re.search(r"nolint[^\n]*\bsimp\b", ctx, re.I):
        return None

    if _header_has_prop_hypothesis(d["header"]):
        return None

    ret = d["ret_type"].strip()
    while ret.startswith("∀"):
        comma_pos = -1
        depth = 0
        for idx, ch in enumerate(ret):
            if ch in "([{⦃":
                depth += 1
            elif ch in ")]}⦄":
                depth = max(0, depth - 1)
            elif depth == 0 and ch == ",":
                comma_pos = idx
                break
        if comma_pos == -1:
            break
        fa_binders = ret[1:comma_pos]
        if _is_prop_binder_type(fa_binders):
            return None
        ret = ret[comma_pos + 1:].strip()

    if _has_top_level_arrow(ret):
        return None

    op = None
    split_res = _split_top_level_op(ret, "↔")
    if split_res is not None:
        op = "↔"
    else:
        split_res = _split_top_level_op(ret, "=")
        if split_res is not None:
            op = "="
    if split_res is None or op is None:
        return None

    lhs, rhs = split_res
    if not lhs or not rhs:
        return None

    lhs_head = extract_simp_lhs_head(ret)
    if not lhs_head or lhs_head in d["binder_vars"]:
        return None
    if re.search(rf"\b{re.escape(lhs_head)}\b", rhs):
        return None

    if op == "=":
        if len(rhs) > 120 or re.search(r"[∀∃∫⨅⨆]|∑'", rhs):
            return None
    else:
        if len(rhs) > 200:
            return None

    return (
        f"{rel}:{d['line']}: [api-design/missing-simp-iff] public {d['kind']} '{d['name']}' "
        f"is an unconditional characterizing '{op}' lemma missing '@[simp]' — "
        f"add '@[simp]' (or mark '-- nolint: simp' if it would loop or fail simpNF)"
    )


def match_structured_type(arg_type: str) -> str | None:
    """Return expected dot-notation namespace if arg_type matches a known structured type."""
    if not arg_type:
        return None
    head = extract_type_head(arg_type)
    if not head:
        return None
    for pat, expected_ns in STRUCTURED_TYPES:
        if head == pat or head.endswith("." + pat):
            return expected_ns
    if "." in head:
        suffix = head.split(".")[-1]
        if suffix in DOT_TYPE_MAP:
            return DOT_TYPE_MAP[suffix]
    return None


def split_camel_tokens(name: str) -> list[str]:
    parts = re.findall(r"[A-Z][a-z0-9]+|[A-Z]+(?=[A-Z][a-z]|$)|[a-z0-9]+", name)
    return [p for p in parts if len(p) >= 4 and p not in GENERIC_IMPORT_TAILS]


def check_file(
    path: Path,
    root: Path,
    added_lines: set[int] | None = None,
    is_new_file: bool = False,
) -> dict:
    rel = path.relative_to(root).as_posix()
    text = path.read_text(encoding="utf-8")
    lines = text.splitlines()

    errors: list[str] = []
    warnings: list[str] = []
    decls: list[dict] = []

    if is_new_file and len(lines) > 1000:
        errors.append(
            f"{rel}: [file-length] newly added file has {len(lines)} lines (> 1000 CI new-file length guard; split module)"
        )
    elif len(lines) > 1500:
        errors.append(f"{rel}: [file-length] file has {len(lines)} lines (> 1500 linter limit)")

    # [module-system] HARD: every TauCeti/**/*.lean file must begin with 'module' (mirrors lake exe module-system)
    if rel.startswith("TauCeti/") and rel != "TauCeti.lean":
        first_code = ""
        in_bc = False
        for raw0 in lines:
            s0 = raw0.strip()
            if in_bc:
                if "-/" in s0:
                    in_bc = False
                continue
            if not s0 or s0.startswith("--"):
                continue
            if s0.startswith("/-"):
                if "-/" not in s0[2:]:
                    in_bc = True
                continue
            first_code = s0
            break
        if first_code != "module":
            errors.append(
                f"{rel}:1: [module-system] TauCeti library module must start with 'module' "
                f"(found {first_code[:40]!r}; CI's 'lake exe module-system' rejects non-module files)"
            )

    in_block_comment = False
    imports: list[tuple[int, str]] = []
    seen_imports: set[str] = set()
    in_tauceti_ns = False
    ns_stack: list[str] = []
    line_namespaces: list[str] = []
    last_import_line = 0

    for lineno, raw in enumerate(lines, 1):
        line_namespaces.append(".".join(ns_stack))

        if len(raw) > 100:
            errors.append(f"{rel}:{lineno}: line length {len(raw)} > 100")

        if "/-" in raw and "-/" not in raw:
            in_block_comment = True
        if in_block_comment:
            if "-/" in raw:
                in_block_comment = False
            continue

        code = strip_line_comment(raw)

        m_imp = re.match(r"^\s*(?:public\s+)?import\s+(\S+)", code)
        if m_imp:
            mod = m_imp.group(1)
            last_import_line = lineno
            if mod in ("Mathlib", "TauCeti"):
                errors.append(f"{rel}:{lineno}: overly broad 'import {mod}'")
            if rel.startswith("TauCeti/") and (
                mod == "TauCetiRoadmap" or mod.startswith("TauCetiRoadmap.")
                or mod == "TauCetiReview" or mod.startswith("TauCetiReview.")
            ):
                errors.append(
                    f"{rel}:{lineno}: [import-boundary] library source must not import '{mod}'"
                )
            if mod in seen_imports:
                errors.append(f"{rel}:{lineno}: duplicate import '{mod}'")
            seen_imports.add(mod)
            imports.append((lineno, mod))

        for pat, msg in FORBIDDEN_PATTERNS:
            if pat.search(code):
                errors.append(f"{rel}:{lineno}: {msg}")

        if "@[expose]" in code or re.search(r"@\[[^\]]*\bexpose\b", code):
            warnings.append(f"{rel}:{lineno}: uses @[expose] — verify consumer genuinely needs unfolding")

        m_ns = re.match(r"^\s*namespace\s+([A-Za-z0-9_.]+)", code)
        m_end = re.match(r"^\s*end(?:\s+([A-Za-z0-9_.]+))?\b", code)
        if m_ns:
            ns_name = m_ns.group(1)
            if ns_name == "TauCeti" or ns_name.startswith("TauCeti."):
                in_tauceti_ns = True
            elif in_tauceti_ns and ns_name.split(".")[0] in MATHLIB_TYPES:
                errors.append(
                    f"{rel}:{lineno}: 'namespace {ns_name}' opened inside 'namespace TauCeti' "
                    f"(breaks dot notation on Mathlib type — put in root '{ns_name}' namespace)"
                )
            ns_stack.append(ns_name)
        elif m_end:
            end_name = m_end.group(1)
            if end_name == "TauCeti":
                in_tauceti_ns = False
            if end_name and ns_stack and ns_stack[-1] == end_name:
                ns_stack.pop()
            elif not end_name and ns_stack:
                popped = ns_stack.pop()
                if popped == "TauCeti":
                    in_tauceti_ns = False

        # Check 4: undocumented change / wrapper-crossing show in added lines
        is_added_line = (added_lines is None) or (lineno in added_lines)
        if is_added_line:
            m_cs = re.search(r"(?:^|[\s(·;⟨,])(change|show)\s+", code)
            if m_cs:
                tactic = m_cs.group(1)
                prev_line = lines[lineno - 2] if lineno >= 2 else ""
                has_comment = ("--" in raw) or ("--" in prev_line) or ("-/" in prev_line)
                if not has_comment:
                    if tactic == "change":
                        errors.append(
                            f"{rel}:{lineno}: [proof-quality] undocumented 'change' — "
                            f"add an explanatory '--' comment on this or the preceding line, "
                            f"or use an explicit rewrite lemma"
                        )
                    elif WRAPPER_SHOW_RE.search(code):
                        errors.append(
                            f"{rel}:{lineno}: [proof-quality] undocumented wrapper-crossing 'show' — "
                            f"add an explanatory '--' comment or use an explicit rewrite lemma"
                        )
                    else:
                        warnings.append(
                            f"{rel}:{lineno}: [proof-quality] undocumented 'show' — "
                            f"add a '--' comment if relying on definitional equality"
                        )

    # Check 6: Unused-import heuristic on added imports
    body_text = strip_comments("\n".join(lines[last_import_line:]))
    for imp_line, mod in imports:
        if added_lines is not None and imp_line not in added_lines:
            continue
        if mod.startswith(("Mathlib.Tactic", "Init", "Std", "Aesop", "Batteries")):
            continue
        segs = mod.split(".")
        tail = segs[-1]
        if tail in GENERIC_IMPORT_TAILS and len(segs) >= 2:
            tail = segs[-2]
        if tail in GENERIC_IMPORT_TAILS or len(tail) < 3:
            continue
        tokens = [tail] + split_camel_tokens(tail)
        if not any(re.search(re.escape(tok), body_text, re.I) for tok in tokens):
            warnings.append(
                f"{rel}:{imp_line}: [placement] added import '{mod}' may be unused "
                f"(neither '{tail}' nor its key tokens appear in file body — verify and trim)"
            )

    # Collect declarations
    decl_starts: list[tuple[int, str, str, bool]] = []
    for idx, raw in enumerate(lines):
        m = DECL_RE.match(raw)
        if m:
            kind = m.group("kind")
            name = m.group("name")
            if not name:
                if kind == "instance":
                    name = f"<anon_instance_{idx + 1}>"
                else:
                    continue
            is_priv = "private" in (m.group("mods") or "")
            decl_starts.append((idx, kind, name, is_priv))

    # Check 8 (file-level): module docstring required for any file with declarations (or > 25 lines)
    has_module_doc = "/-!" in text[:3000]
    if not has_module_doc and (len(decl_starts) > 0 or len(lines) > 25):
        errors.append(f"{rel}: [documentation] missing module docstring '/-! ... -/'")

    mod_doc_match = re.search(r"/-!(.*?)-/", text, re.S)
    if mod_doc_match:
        md_body = mod_doc_match.group(1)
        for bad_kw in [r"\broadmap\b", r"\bPR\s*#\d+", r"\blayer\s+\d+\b", r"\bTauCetiRoadmap\b"]:
            if re.search(bad_kw, md_body, re.I):
                errors.append(
                    f"{rel}: [documentation] module docstring mentions forbidden process/roadmap text matching /{bad_kw}/"
                )

    long_proofs: list[tuple[str, str, int, int]] = []
    for i, (start_idx, kind, name, is_priv) in enumerate(decl_starts):
        end_idx = decl_starts[i + 1][0] if i + 1 < len(decl_starts) else len(lines)
        block = lines[start_idx:end_idx]
        while block and (
            not block[-1].strip()
            or block[-1].strip().startswith(("--", "/-", "end ", "section", "variable", "open ", "@[", "#"))
        ):
            block.pop()
        end_line = start_idx + len(block)

        code_lines = 0
        comment_lines = 0
        in_body = False
        in_c = False
        for bl in block:
            s = bl.strip()
            if s.startswith("/-"):
                in_c = True
            if in_c:
                if "-/" in s:
                    in_c = False
                continue
            if not in_body:
                if ":=" in bl:
                    in_body = True
                    after = bl.split(":=", 1)[1].strip()
                    if after and not after.startswith("--"):
                        code_lines += 1
            else:
                if s and not s.startswith("--"):
                    code_lines += 1
                if "--" in bl:
                    comment_lines += 1

        attrs, has_doc = extract_attrs_and_docstring(lines, start_idx)
        attr_str = " ".join(attrs)
        parts = extract_header_and_parts(block, kind, name)
        enclosing_ns = line_namespaces[start_idx] if start_idx < len(line_namespaces) else ""
        is_added = (added_lines is None) or ((start_idx + 1) in added_lines)
        is_touched = (added_lines is None) or any(
            ln in added_lines for ln in range(start_idx + 1, max(start_idx + 2, end_line + 1))
        )

        decls.append({
            "file": rel,
            "line": start_idx + 1,
            "kind": kind,
            "name": name,
            "private": is_priv,
            "body_lines": code_lines,
            "attrs": attr_str,
            "has_doc": has_doc,
            "enclosing_ns": enclosing_ns,
            "header": parts["header"],
            "body": parts["body"],
            "ret_type": parts["ret_type"],
            "binder_vars": parts["binder_vars"],
            "first_main_arg_type": parts["first_main_arg_type"],
            "is_added": is_added,
            "is_touched": is_touched,
        })

        if kind in ("theorem", "lemma") and code_lines >= 40 and comment_lines == 0 and is_touched:
            warnings.append(
                f"{rel}:{start_idx + 1}: [proof-quality] proof of '{name}' is {code_lines} code lines "
                f"with zero '--' comments; add short comments explaining its structure"
            )
        # Only declarations this PR touches: untouched pre-existing main declarations in a modified
        # file are not the PR's responsibility (class: diff-scope).
        if kind in ("theorem", "lemma") and code_lines > 50 and is_touched:
            long_proofs.append((rel, name, start_idx + 1, code_lines))
            errors.append(
                f"{rel}:{start_idx + 1}: proof of '{name}' is {code_lines} code lines (> 50 limit; split or justify in Q5)"
            )

    local_defs = {
        d["name"].split(".")[-1]
        for d in decls
        if d["kind"] in ("def", "abbrev", "structure", "class", "inductive")
    }

    for d in decls:
        short_name = d["name"].split(".")[-1]
        full_name = f"{d['enclosing_ns']}.{d['name']}" if d["enclosing_ns"] else d["name"]
        has_simp = bool(re.search(r"\bsimp\b", d["attrs"]))
        has_ext_or_grind = bool(re.search(r"\b(?:ext|grind)\b", d["attrs"]))

        # Dead private code check (existing)
        if d["private"] and not d["name"].startswith("<anon_"):
            count = len(re.findall(rf"\b{re.escape(short_name)}\b", text))
            if count <= 1:
                errors.append(
                    f"{rel}:{d['line']}: unused private declaration '{d['name']}' (dead code — delete it!)"
                )

        # Underscore-prefixed unused hypothesis binder check (generality)
        if d["is_touched"] and d["kind"] in ("theorem", "lemma"):
            unused_hyps = re.findall(r"[({]\s*(_h[A-Za-z0-9_']*)\s*:", d["header"])
            if unused_hyps:
                errors.append(
                    f"{rel}:{d['line']}: [generality] {d['kind']} '{d['name']}' has underscore-prefixed "
                    f"unused hypothesis binder(s) {unused_hyps} — drop unused hypotheses instead of silencing!"
                )

        # Check 3: Under-exposed private helper check
        if d["private"] and d["is_touched"] and d["kind"] in ("theorem", "lemma"):
            refs_local = any(re.search(rf"\b{re.escape(ld)}\b", d["header"]) for ld in local_defs)
            if not refs_local:
                warnings.append(
                    f"{rel}:{d['line']}: [api-design/placement] private {d['kind']} '{d['name']}' "
                    f"references no local defs from this file — consider exposing as public in a general file"
                )

        # Check 1: Typeclass-valued public theorem/lemma detector
        if not d["private"] and d["is_touched"] and d["kind"] in ("theorem", "lemma"):
            cons = final_consequent(d["ret_type"])
            head = extract_type_head(cons)
            head_tail = head.split(".")[-1] if head else ""
            if head_tail in STRONG_TYPECLASSES:
                warnings.append(
                    f"{rel}:{d['line']}: [api-design] public {d['kind']} '{d['name']}' has typeclass "
                    f"return type '{head}' — typeclass-valued facts should be 'instance', not '{d['kind']}'"
                )
            elif head_tail in SOFT_TYPECLASSES:
                warnings.append(
                    f"{rel}:{d['line']}: [api-design] public {d['kind']} '{d['name']}' returns '{head}' "
                    f"— verify whether 'instance' is expected or a '{d['kind']}' is intentional"
                )

        # Check 2b: Hard-error on @[simp] lemma with bare-variable LHS head
        if d["is_touched"] and has_simp and d["kind"] in ("theorem", "lemma"):
            lhs_head = extract_simp_lhs_head(d["ret_type"])
            if lhs_head and lhs_head in d["binder_vars"]:
                errors.append(
                    f"{rel}:{d['line']}: [api-design/simpNF] @[simp] {d['kind']} '{d['name']}' has "
                    f"bare-variable LHS head '{lhs_head}' (simpNF trap — remove @[simp] or rewrite LHS)"
                )

        # Check 2c: Hard-error on unconditional characterizing iff / = lemma missing @[simp]
        missing_simp_err = check_missing_simp_iff(d, lines, rel)
        if missing_simp_err:
            errors.append(missing_simp_err)

        # Check 2a: New public def/structure/abbrev characteristic-API check
        if not d["private"] and d["is_added"] and d["kind"] in ("def", "structure", "abbrev"):
            has_api = has_ext_or_grind or has_simp
            if not has_api:
                for other in decls:
                    if other is d or other["private"]:
                        continue
                    if other["kind"] not in ("theorem", "lemma"):
                        continue
                    o_short = other["name"].split(".")[-1]
                    o_has_tag = bool(re.search(r"\b(?:simp|ext|grind)\b", other["attrs"]))
                    mentions_def = bool(re.search(rf"\b{re.escape(short_name)}\b", other["header"]))
                    if o_short in (f"{short_name}_def", f"{short_name}_apply", f"mem_{short_name}_iff", f"mem_{short_name}"):
                        has_api = True
                        break
                    if mentions_def and (o_has_tag or o_short.endswith(("_def", "_apply", "_iff", "_empty", "_singleton", "_univ"))):
                        has_api = True
                        break
            if not has_api:
                warnings.append(
                    f"{rel}:{d['line']}: [api-design] new public {d['kind']} '{d['name']}' has no "
                    f"characteristic API lemma (*_def/*_apply/mem_*_iff or @[simp]/@[grind]/@[ext]) in this file"
                )

        # Check 4b: Bare ':= rfl' warning on public theorems/lemmas (excluding *_def)
        if not d["private"] and d["is_touched"] and d["kind"] in ("theorem", "lemma"):
            if not short_name.endswith(("_def", "_rfl")):
                body_stripped = d["body"].strip()
                if re.match(r"^:=\s*(?:by\s+)?rfl\b", body_stripped):
                    warnings.append(
                        f"{rel}:{d['line']}: [api-design] public {d['kind']} '{d['name']}' uses bare "
                        f"':= rfl' — consider ':= (rfl)' to avoid defeq leakage"
                    )

        # Check 5: Expanded dot-notation namespace check
        if not d["private"] and d["is_touched"] and d["kind"] in ("theorem", "lemma", "def"):
            expected_ns = match_structured_type(d["first_main_arg_type"])
            if expected_ns:
                exp_tail = expected_ns.split(".")[-1]
                ns_parts = full_name.split(".")[:-1]
                if expected_ns not in full_name and exp_tail not in ns_parts:
                    warnings.append(
                        f"{rel}:{d['line']}: [naming] public {d['kind']} '{full_name}' has first main "
                        f"argument of type '{d['first_main_arg_type']}' — consider namespace '{expected_ns}' for dot notation"
                    )

        # Check 8: Docstring completeness on newly added public declarations
        if not d["private"] and d["is_added"] and not d["has_doc"]:
            if d["kind"] in ("def", "structure", "class", "abbrev", "inductive"):
                errors.append(
                    f"{rel}:{d['line']}: [documentation] new public {d['kind']} '{d['name']}' "
                    f"is missing a '/-- ... -/' docstring"
                )
            elif d["kind"] == "theorem":
                is_aux = has_simp or has_ext_or_grind or short_name.endswith(AUX_THEOREM_SUFFIXES)
                if not is_aux and d["body_lines"] >= 5:
                    errors.append(
                        f"{rel}:{d['line']}: [documentation] new public main theorem '{d['name']}' "
                        f"is missing a '/-- ... -/' docstring"
                    )
                else:
                    warnings.append(
                        f"{rel}:{d['line']}: [documentation] new public theorem '{d['name']}' "
                        f"has no '/-- ... -/' docstring"
                    )
            elif d["kind"] == "instance":
                if d["body_lines"] >= 5 or not d["name"].startswith("<anon_"):
                    warnings.append(
                        f"{rel}:{d['line']}: [documentation] new instance '{d['name']}' "
                        f"has no '/-- ... -/' docstring (add one if non-obvious)"
                    )

    # Check 9 [defsWithUnderscore] (Mathlib env linter): non-Prop def/abbrev/opaque/structure/
    # class/inductive leaf names must not contain '_'. Exempt via '@[nolint defsWithUnderscore]'
    # or a ': Prop' def/abbrev/opaque.
    for idx, kind, name, is_priv in decl_starts:
        if kind not in ("def", "abbrev", "opaque", "structure", "class", "inductive"):
            continue
        leaf = name.split(".")[-1]
        if "_" not in leaf.replace("_root_", ""):
            continue
        ctx = "\n".join(lines[max(0, idx - 4): idx + 1])
        if re.search(r"nolint[^\]]*defsWithUnderscore", ctx):
            continue
        if kind in ("def", "abbrev", "opaque"):
            head_parts: list[str] = []
            for off, hline in enumerate(lines[idx: min(len(lines), idx + 25)]):
                if off > 0 and (not hline.strip() or DECL_RE.match(hline)):
                    break
                hc = strip_line_comment(hline)
                head_parts.append(hc)
                if ":=" in hc or re.search(r"\bwhere\b", hc):
                    break
            head = " ".join(head_parts).split(":=")[0]
            head = re.split(r"\bwhere\b", head)[0]
            if re.search(r":\s*Prop\s*$", head.strip()):
                continue
        style = "UpperCamelCase" if kind in ("structure", "class", "inductive") else "lowerCamelCase"
        errors.append(
            f"{rel}:{idx + 1}: [defsWithUnderscore] {kind} '{name}' has '_' in its leaf name; "
            f"use {style} (Mathlib defsWithUnderscore linter)"
        )

    # Check 10 [structure-field-docString] (Mathlib docBlame / TauCeti docString): every public
    # field of a public structure/class needs a '/-- ... -/' docstring directly above it
    # (supports arbitrary body indent, attributes between docstring and field, and multiline headers).
    for idx, kind, name, is_priv in decl_starts:
        if kind not in ("structure", "class") or is_priv:
            continue
        j = idx
        while j < len(lines) and not re.search(r"\bwhere\b", strip_line_comment(lines[j])):
            if j > idx and (lines[j].strip() == "" or DECL_RE.match(lines[j])):
                j = -1
                break
            j += 1
        if j < 0 or j >= len(lines):
            continue
        base_indent = len(lines[idx]) - len(lines[idx].lstrip())
        field_indent: int | None = None
        k = j + 1
        prev_doc = False
        in_doc = False
        while k < len(lines):
            raw = lines[k]
            s = raw.strip()
            if s == "":
                break
            indent = len(raw) - len(raw.lstrip())
            if indent <= base_indent:
                break
            if in_doc:
                if "-/" in s:
                    in_doc = False
                    prev_doc = True
                k += 1
                continue
            if s.startswith("/--"):
                if "-/" in s[3:]:
                    prev_doc = True
                else:
                    in_doc = True
                    prev_doc = False
                k += 1
                continue
            if s.startswith("/-"):
                if "-/" not in s[2:]:
                    in_doc = True
                k += 1
                continue
            if s.startswith("--") or s.startswith("deriving"):
                k += 1
                continue
            if s.startswith("@["):
                # Attribute on the upcoming field preserves prev_doc
                k += 1
                continue
            if field_indent is None:
                field_indent = indent
            if indent == field_indent:
                code_k = strip_line_comment(s)
                # Detect field header on this line or continued onto following indented lines
                fm = re.match(
                    r"(private\s+|protected\s+)?([A-Za-z_][A-Za-z0-9_']*)\b",
                    code_k,
                )
                if fm and fm.group(2) not in ("deriving", "where", "extends"):
                    header_chunk = code_k
                    look = k + 1
                    while (
                        ":" not in header_chunk
                        and ":=" not in header_chunk
                        and look < len(lines)
                        and lines[look].strip()
                        and (len(lines[look]) - len(lines[look].lstrip())) > field_indent
                    ):
                        header_chunk += " " + strip_line_comment(lines[look].strip())
                        look += 1
                    # Exclude constructor line 'mk ::' and default-only overrides 'foo := ...'
                    has_type_colon = bool(re.search(r"(?<!:):(?!:|=)", header_chunk))
                    if has_type_colon and not (fm.group(1) or "").startswith("private"):
                        if not prev_doc:
                            errors.append(
                                f"{rel}:{k + 1}: [structure-field-docString] field '{fm.group(2)}' of "
                                f"{kind} '{name}' lacks a '/-- ... -/' docstring"
                            )
                prev_doc = False
            k += 1

    return {
        "file": rel,
        "errors": errors,
        "warnings": warnings,
        "decls": decls,
        "long_proofs": long_proofs,
    }


def check_flat_siblings(changed_files: list[Path], root: Path) -> list[str]:
    warnings: list[str] = []
    checked_dirs: set[Path] = set()
    for f in changed_files:
        d = f.parent
        if d in checked_dirs:
            continue
        checked_dirs.add(d)
        stems = sorted(p.stem for p in d.glob("*.lean"))
        for s in stems:
            if len(s) < 3 or s in ("Basic", "Defs", "Lemmas"):
                continue
            children = [
                other for other in stems
                if other != s and other.startswith(s) and other[len(s):len(s) + 1].isupper()
            ]
            if children:
                rel_dir = d.relative_to(root).as_posix()
                warnings.append(
                    f"{rel_dir}: flat sibling files '{s}.lean' and {[c + '.lean' for c in children]} — "
                    f"placement rubric may require moving to '{s}/Basic.lean' + '{s}/<Suffix>.lean'"
                )
    return warnings


def extract_theorem_hyps(changed: list[Path], root: Path) -> dict[str, list[str]]:
    """Map public theorem/lemma names (full & leaf) to their explicit Prop-style (h... : ...) binder names."""
    out: dict[str, list[str]] = {}
    for f in changed:
        lines = f.read_text(encoding="utf-8", errors="replace").splitlines()
        for i, line in enumerate(lines):
            m = DECL_RE.match(line.strip())
            if not m or m.group("kind") not in ("theorem", "lemma") or "private" in (m.group("mods") or ""):
                continue
            name = m.group("name") or ""
            if not name:
                continue
            # Grab signature up to ':='
            sig_parts = [line]
            for k in range(i + 1, min(len(lines), i + 25)):
                sig_parts.append(lines[k])
                if ":=" in lines[k]:
                    break
            sig = " ".join(sig_parts).split(":=", 1)[0]
            # Extract explicit parenthesized (h... : ...) hypothesis binders
            hyps = re.findall(r"\((h[A-Za-z0-9_']*)\s*:", sig)
            if hyps:
                out[name] = hyps
                out[name.rsplit(".", 1)[-1]] = hyps
    return out


def _load_canonical_roadmap_areas() -> set[str] | None:
    """Load canonical TauCetiRoadmap area names (24h cached in /tmp/tauceti-roadmaps-cache.json)."""
    import json, time
    rm_cache = Path("/tmp/tauceti-roadmaps-cache.json")
    try:
        if rm_cache.exists() and (time.time() - rm_cache.stat().st_mtime) < 86400:
            cached = json.loads(rm_cache.read_text(encoding="utf-8"))
            if isinstance(cached, list) and cached:
                return set(cached)
    except Exception:
        pass
    try:
        pr = subprocess.run(
            ["gh", "api", "repos/TauCetiProject/TauCetiRoadmap/git/trees/main?recursive=1",
             "--jq", '[.tree[] | select(.path | endswith("/README.md") or endswith("/STATUS.md")) | .path | split("/")[-2]] | unique'],
            capture_output=True, text=True, timeout=15,
        )
        if pr.returncode == 0 and pr.stdout.strip():
            names = json.loads(pr.stdout)
            if isinstance(names, list) and len(names) > 100:
                valid = set(names)
                try:
                    rm_cache.write_text(json.dumps(sorted(valid)), encoding="utf-8")
                except Exception:
                    pass
                return valid
    except Exception:
        pass
    return None


def _body_lines_outside_quotes_and_fences(body: str):
    """Yield body lines that are not inside Markdown fences or blockquotes."""
    fence = None
    for line in (body or "").splitlines():
        stripped = line.lstrip()
        marker = stripped[:3]
        if marker in {TRIPLE_BACKTICK, "~~~"}:
            if fence is None:
                fence = marker
            elif fence == marker:
                fence = None
            continue
        if fence is None and not stripped.startswith(">"):
            yield line


def _parse_declared_roadmap_area(body: str, areas: set[str] | None) -> tuple[bool, str | None]:
    present = False
    values: set[str] = set()
    invalid = False
    for line in _body_lines_outside_quotes_and_fences(body):
        if not re.match(r"^Roadmap\s*:", line):
            continue
        present = True
        match = re.fullmatch(r"Roadmap:\s*(\S+)\s*", line)
        if match is None:
            invalid = True
            continue
        value = match.group(1)
        if value != "none" and areas is not None and value not in areas:
            invalid = True
        else:
            values.add(value)
    if invalid or len(values) != 1:
        return present, None
    return present, next(iter(values))


def _parse_consumer_roadmap_areas(body: str, areas: set[str] | None) -> set[str]:
    found: set[str] = set()
    for line in _body_lines_outside_quotes_and_fences(body):
        match = re.fullmatch(r"Consumer roadmap:\s*(\S+)\s*", line)
        if match and (areas is None or match.group(1) in areas):
            found.add(match.group(1))
    return found


def _parse_target_roadmap_areas(body: str, areas: set[str] | None) -> set[str]:
    import json
    found: set[str] = set()
    for match in _TARGET_MARKER_RE.finditer(body or ""):
        try:
            focus = json.loads(match.group(1)).get("focus")
        except (json.JSONDecodeError, AttributeError):
            continue
        if isinstance(focus, str) and (areas is None or focus in areas):
            found.add(focus)
    return found


def _parse_cited_roadmap_areas(body: str, areas: set[str] | None) -> set[str]:
    if not body:
        return set()
    found: set[str] = set()
    for m in re.finditer(r"TauCetiRoadmap/([A-Za-z0-9]+)", body):
        if areas is None or m.group(1) in areas:
            found.add(m.group(1))
    for m in re.finditer(r"\b([A-Za-z0-9]+)/(?:README\.md|Suggested\.lean)", body):
        if areas is None or m.group(1) in areas:
            found.add(m.group(1))
    return found


def check_roadmap_label(body: str, areas: set[str] | None = None) -> list[str]:
    """[roadmap-label] HARD: reproduce Tau Ceti's roadmap_label.py classifier and hard-fail
    whenever a PR body would classify as 'roadmap/Unknown'."""
    if areas is None:
        areas = _load_canonical_roadmap_areas()

    declared_present, declared = _parse_declared_roadmap_area(body, areas)
    if declared_present and declared is None:
        return [
            "PR body: [roadmap-label] PR would classify as 'roadmap/Unknown' — "
            "invalid, non-canonical, or conflicting 'Roadmap:' declaration"
        ]

    targets = _parse_target_roadmap_areas(body, areas)
    cited = _parse_cited_roadmap_areas(body, areas)
    indirect = targets | cited

    if declared is not None:
        if declared == "none":
            if indirect:
                return [
                    f"PR body: [roadmap-label] PR would classify as 'roadmap/Unknown' — "
                    f"'Roadmap: none' conflicts with cited/target roadmap area(s): "
                    f"{', '.join(sorted(indirect))}"
                ]
            return []
        consumers = _parse_consumer_roadmap_areas(body, areas)
        remaining = indirect - consumers
        conflicts = remaining - {declared}
        if conflicts:
            return [
                f"PR body: [roadmap-label] PR would classify as 'roadmap/Unknown' — "
                f"'Roadmap: {declared}' conflicts with cited/target area(s) "
                f"{', '.join(sorted(conflicts))}; remove the citation or add "
                f"'Consumer roadmap: <Area>' for supplier work"
            ]
        return []

    if len(indirect) != 1:
        return [
            f"PR body: [roadmap-label] PR would classify as 'roadmap/Unknown' — "
            f"missing 'Roadmap: <Area>' header (indirect area(s): {sorted(indirect)})"
        ]
    return []


def extract_q3_audit_targets(
    changed_files: list[Path],
    repo_root: Path,
    base_ref: str = "origin/main",
) -> tuple[set[str], list[str]]:
    """Return (instance_classes, private_theorems_with_hyps) newly added in the diff."""
    tracked_classes = ("CompleteSpace", "ProperSpace", "FiniteDimensional", "SigmaFinite", "IsFiniteMeasure")
    inst_classes: set[str] = set()
    priv_thms: list[str] = []
    for path in changed_files:
        rel = path.relative_to(repo_root).as_posix()
        try:
            diff_out = subprocess.check_output(
                ["git", "diff", "-U0", base_ref, "--", rel],
                cwd=repo_root, text=True, stderr=subprocess.DEVNULL,
            )
        except Exception:
            diff_out = ""
        added_lines = [ln[1:] for ln in diff_out.splitlines() if ln.startswith("+") and not ln.startswith("+++")]
        if not added_lines and path.exists():
            added_lines = path.read_text(encoding="utf-8", errors="ignore").splitlines()
        joined = "\n".join(added_lines)
        for cls in tracked_classes:
            if re.search(rf"variable[^\n]*\[[^\]]*{cls}", joined) or re.search(
                rf"(?:theorem|lemma)[^\n]*\[[^\]]*{cls}", joined
            ):
                inst_classes.add(cls)
        # Scan newly added private theorems with explicit hypotheses (h... : ...)
        for i, ln in enumerate(added_lines):
            m = re.match(r"^\s*private\s+(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_.']*)", ln)
            if not m:
                continue
            name = m.group(1)
            sig_chunk = "\n".join(added_lines[i : min(i + 8, len(added_lines))])
            sig_head = sig_chunk.split(":=", 1)[0]
            if re.search(r"\(\s*h[A-Za-z0-9_']*\s*:", sig_head):
                if name not in priv_thms:
                    priv_thms.append(name)
    return inst_classes, priv_thms


def check_pr_body(
    body_path: Path,
    long_proofs: list[tuple[str, str, int, int]],
    max_proof_info: tuple[str, int] | None = None,
    decl_hyps: dict[str, list[str]] | None = None,
    q3_required_instances: set[str] | None = None,
    q3_required_privates: list[str] | None = None,
) -> tuple[list[str], list[str]]:
    errors: list[str] = []
    warnings: list[str] = []
    text = body_path.read_text(encoding="utf-8")

    # Strict PR metadata & Roadmap header validation (prevents roadmap/Unknown and malformed bodies)
    non_empty_lines = [l for l in text.splitlines() if l.strip()]
    roadmap_lines = [l for l in text.splitlines() if re.match(r"^roadmap\s*:", l.strip(), re.I)]
    if not non_empty_lines:
        errors.append("PR body: file is empty")
    elif not re.match(r"^Roadmap: (?:none|[A-Za-z][A-Za-z0-9_-]*)$", non_empty_lines[0].strip()):
        errors.append(
            f"PR body: first non-empty line MUST be exactly 'Roadmap: <CanonicalAreaName>' (or 'Roadmap: none') "
            f"with no backticks, repo prefix, or extra text (got: {non_empty_lines[0].strip()!r})"
        )
    else:
        rm_name = non_empty_lines[0].strip().split(":", 1)[1].strip()
        if rm_name != "none":
            # Verify against canonical TauCetiProject/TauCetiRoadmap names (cached 24h)
            import json, time
            rm_cache = Path("/tmp/tauceti-roadmaps-cache.json")
            valid_roadmaps = None
            try:
                if rm_cache.exists() and (time.time() - rm_cache.stat().st_mtime) < 86400:
                    valid_roadmaps = set(json.loads(rm_cache.read_text(encoding="utf-8")))
            except Exception:
                valid_roadmaps = None
            if valid_roadmaps is None:
                try:
                    pr = subprocess.run(
                        ["gh", "api", "repos/TauCetiProject/TauCetiRoadmap/git/trees/main?recursive=1",
                         "--jq", '[.tree[] | select(.path | endswith("/README.md") or endswith("/STATUS.md")) | .path | split("/")[-2]] | unique'],
                        capture_output=True, text=True, timeout=15,
                    )
                    if pr.returncode == 0 and pr.stdout.strip():
                        names = json.loads(pr.stdout)
                        if isinstance(names, list) and len(names) > 100:
                            valid_roadmaps = set(names)
                            try:
                                rm_cache.write_text(json.dumps(sorted(valid_roadmaps)), encoding="utf-8")
                            except Exception:
                                pass
                except Exception:
                    valid_roadmaps = None
            if valid_roadmaps is not None and rm_name not in valid_roadmaps:
                close = [n for n in sorted(valid_roadmaps) if rm_name.lower() in n.lower() or n.lower() in rm_name.lower()][:5]
                hint = f" (closest: {', '.join(close)})" if close else ""
                errors.append(
                    f"PR body: Roadmap '{rm_name}' does not match any canonical roadmap in TauCetiProject/TauCetiRoadmap{hint}"
                )
    if len(roadmap_lines) > 1:
        errors.append(f"PR body: duplicate 'Roadmap:' lines ({len(roadmap_lines)} found); keep exactly one on line 1")
    if "<CanonicalAreaName" in text or re.search(r"(?m)^(?:-\s*)?(?:\*\*)?(?:Roadmap|Q[1-5][^:]*):(?:\*\*)?\s*…\s*$", text):
        errors.append("PR body: contains unreplaced template placeholder ('<CanonicalAreaName' or bare '…')")
    if re.search(r"\b(TODO|TBD|FIXME|XXX)\b", text):
        errors.append("PR body: contains unresolved placeholder marker (TODO/TBD/FIXME/XXX)")
    if re.search(r"(?i)\b(stacked on (?:PR )?#?\d+|depends on unmerged|based on unmerged|branches? off (?:PR )?#\d+)\b", text):
        errors.append("PR body: references stacking on an unmerged PR (Tau Ceti auto-closes stacked PRs)")

    errors.extend(check_roadmap_label(text))

    # Check unbalanced backticks outside fenced code blocks
    in_fence = False
    for b_lineno, b_line in enumerate(text.splitlines(), 1):
        if b_line.strip().startswith(TRIPLE_BACKTICK):
            in_fence = not in_fence
            continue
        if not in_fence and b_line.count(BACKTICK) % 2 == 1:
            errors.append(
                f"PR body:{b_lineno}: unbalanced backtick ('{BACKTICK}') — check for shell-mangled formatting"
            )

    concrete_q2_re = re.compile(
        rf"{BACKTICK}[^{BACKTICK}]+{BACKTICK}|\"[^\"]+\"|'[^']+'|#\d+|\b[A-Za-z0-9_]+\.lean\b"
    )

    q_expected_topics = {
        "Q1": (r"mathlib", "Q1 Mathlib duplicates"),
        "Q2": (r"tau\s*ceti|duplicate", "Q2 Tau Ceti duplicates, on main and in open PRs"),
        "Q3": (r"hypothes", "Q3 Hypotheses"),
        "Q4": (r"section|variable", "Q4 Section variables"),
        "Q5": (r"proof|50", "Q5 Proofs of at most 50 lines"),
    }

    for q in ["Q1", "Q2", "Q3", "Q4", "Q5"]:
        m = re.search(rf"^\s*[-*]\s*(?:\*\*|__)?\s*({q}(?!\d)[^:\n]*):(?:\*\*|__)?[ \t]*(.*)$", text, re.M)
        if not m:
            errors.append(f"PR body: missing '- {q} ...:' line in Quality pass block")
            continue
        q_heading = m.group(1).strip()
        topic_pat, canonical_label = q_expected_topics[q]
        if not re.search(topic_pat, q_heading, re.I):
            errors.append(
                f"PR body: [quality-pass/q-template-topic] {q} heading '{q_heading}' does not match "
                f"canonical template topic '{canonical_label}'"
            )
        val = re.sub(r"^(?:\*\*|__)\s*", "", m.group(2).strip())
        if val and not re.match(r"^(changed|checked|declined|n/a)\b", val, re.I):
            errors.append(
                f"PR body: {q} line must start with changed/checked/declined/n/a (got: {val[:40]!r})"
            )
        elif not val and q != "Q3":
            errors.append(f"PR body: {q} line is empty")

        if q == "Q2":
            if not re.search(r"(look|search|grep|check|inspect)", val, re.I):
                warnings.append("PR body: Q2 note should explicitly state what you searched/looked for")
            if not concrete_q2_re.search(val):
                warnings.append(
                    "PR body: Q2 should name concrete search terms (backticked identifiers, files, or PR #s checked)"
                )

        if q == "Q3":
            # Collect Q3 inline text plus any indented/numbered sub-bullets until next Q-item or heading
            q3_end = m.end()
            sub_lines: list[tuple[int, str]] = []
            rest = text[q3_end:].splitlines()
            base_lineno = text[:q3_end].count("\n") + 1
            for offset, sl in enumerate(rest, 1):
                if re.match(r"^\s*[-*]\s*(?:\*\*|__)?\s*Q[1-5]\b", sl) or re.match(r"^#+\s", sl):
                    break
                if re.match(r"^\s+(?:\d+[a-z]?\.|[-*])\s+", sl):
                    sub_lines.append((base_lineno + offset, sl.strip()))
            ce_re = re.compile(
                r"\b(counterexample|fails?\s+(?:for|when|on|if)|without\s+(?:it|this)|witness|false\s+(?:for|when)|e\.g\.)\b",
                re.I,
            )
            kept_re = re.compile(r"\b(kept|keep|retain(?:ed)?|necessary|needed|required|tight|minimal)\b", re.I)
            if not sub_lines and re.match(r"^(checked|changed)\b", val, re.I):
                if kept_re.search(val) and not ce_re.search(val):
                    warnings.append(
                        "PR body: Q3 starts with 'checked'/'changed' and mentions kept hypotheses without a "
                        "counterexample (note: 'declined' is valid for consistency-kept hypotheses)"
                    )
            for lno, sl in sub_lines:
                sm = re.search(r":\s*(checked|changed|declined|n/a)\b", sl, re.I)
                if not sm:
                    warnings.append(f"PR body:{lno}: Q3 sub-item missing status word (checked/changed/declined/n/a)")
                    continue
                status_word = sm.group(1).lower()
                if status_word in ("checked", "changed"):
                    body_part = sl[sm.end():]
                    if kept_re.search(body_part) and not ce_re.search(body_part):
                        warnings.append(
                            f"PR body:{lno}: Q3 sub-item '{status_word}' mentions kept hypotheses without a counterexample"
                        )
                    # Cross-check explicit (h... : ...) hypotheses of any named public theorem on this line
                    if decl_hyps:
                        for ident in re.findall(r"`([A-Za-z_][A-Za-z0-9_.']*)`", sl[:sm.start()]):
                            leaf = ident.rsplit(".", 1)[-1]
                            hyps = decl_hyps.get(ident) or decl_hyps.get(leaf) or []
                            missing = [h for h in hyps if not re.search(rf"\b{re.escape(h)}\b", body_part)]
                            if missing:
                                warnings.append(
                                    f"PR body:{lno}: [quality-pass] Q3 '{status_word}' for '{ident}' omits explicit "
                                    f"hypothesis(es) {', '.join(missing)} — add counterexamples or mark 'declined'"
                                )
            q3_full = val + "\n" + "\n".join(sl for _, sl in sub_lines)
            if q3_required_instances:
                for cls in sorted(q3_required_instances):
                    if not re.search(rf"{re.escape(cls)}", q3_full):
                        errors.append(
                            f"PR body: [quality-pass/q3-instance] diff uses [{cls} ...] instance argument(s) "
                            f"on theorems/variables, but Q3 does not account for {cls} (mark dropped, needed "
                            f"to state, kept with counterexample, or declined with reason)"
                        )
            if q3_required_privates:
                missing_priv = [
                    nm for nm in q3_required_privates
                    if not re.search(rf"{re.escape(nm.rsplit('.', 1)[-1])}", q3_full)
                ]
                if missing_priv:
                    errors.append(
                        f"PR body: [quality-pass/q3-private-theorem] Q3 omits newly added private theorem(s) "
                        f"with explicit hypotheses: {', '.join(missing_priv)} — account for every private "
                        f"theorem's hypotheses in Q3"
                    )

        if q == "Q5":
            m_max = re.search(
                r"(?:max(?:imum)?|longest)\s+(?:proof(?:\s+length)?\s*(?:is|=|:|of)?\s*)?(\d+)\s*(?:code\s+)?(?:lines?|L\b)"
                r"|(\d+)\s*(?:code\s+)?(?:lines?|L\b)\s*(?:max|longest)",
                val,
                re.I,
            )
            if m_max and max_proof_info is not None:
                stated = int(m_max.group(1) or m_max.group(2))
                actual_name, actual_max = max_proof_info
                if actual_max > 50 and stated <= 50:
                    errors.append(
                        f"PR body: Q5 states max proof length {stated}L, but actual max is "
                        f"{actual_max}L ('{actual_name}' > 50L)"
                    )
                elif stated != actual_max:
                    warnings.append(
                        f"PR body: Q5 states max proof length {stated}L, but exact computed max is "
                        f"{actual_max}L ('{actual_name}') — sync Q5 to exact count"
                    )

            if long_proofs:
                if re.search(r"\bno proof.*(over|exceed|>)\s*50\b|\ball proofs?\s*(<=|≤|under|at most)\s*50\b", val, re.I):
                    errors.append(
                        f"PR body: Q5 claims all proofs <= 50 lines, but {len(long_proofs)} proof(s) exceed 50 lines: "
                        + ", ".join(f"{n} ({cnt}L)" for _, n, _, cnt in long_proofs)
                    )
                elif val.lower().startswith("checked"):
                    warnings.append(
                        f"PR body: Q5 starts with 'checked' despite {len(long_proofs)} proof(s) > 50 lines — "
                        f"use 'declined' or justify why each cannot be split"
                    )
                unexplained = [
                    f"{n} ({cnt}L)" for _, n, _, cnt in long_proofs
                    if n.split(".")[-1] not in val
                ]
                if unexplained:
                    warnings.append(
                        f"PR body: Q5 does not explicitly name/justify >50L proof(s): {', '.join(unexplained)}"
                    )

    if re.search(r"\b(theorem|lemma|def)\s{2,}", text):
        warnings.append("PR body: suspicious double-space after theorem/lemma/def — check for shell-stripped backticks!")

    return errors, warnings


TRIVIAL_DECL_RE = re.compile(r"^\s*(?:private\s+|protected\s+)*(theorem|lemma)\s+([^\s(\[{:]+)")
INLINE_CALL_RE = re.compile(r"\b(simp only|simpa only|simpa|simp|rw|rwa)\s*\[([^\[\]]*(?:\[[^\[\]]*\][^\[\]]*)*)\]")


def check_semantic_patterns(changed: list[Path], root: Path, base: str) -> list[str]:
    """[reuse] zero-consumer trivial 'by simp' lemmas; [proof-quality] repeated inline simp/rw chains."""
    warnings: list[str] = []
    texts = {f: f.read_text(encoding="utf-8") for f in changed}
    for f, text in texts.items():
        rel = f.relative_to(root).as_posix()
        added = get_added_lines(base, rel, root)
        lines = text.splitlines()
        # (a) zero-consumer trivial by simp/simpa lemmas
        for i, line in enumerate(lines):
            m = TRIVIAL_DECL_RE.match(line)
            if not m or (added and (i + 1) not in added):
                continue
            name = m.group(2)
            short = name.split(".")[-1]
            if short.endswith("_def"):
                continue
            j = i - 1
            attrs = line
            while j >= 0 and lines[j].strip() and not TRIVIAL_DECL_RE.match(lines[j]):
                attrs += lines[j]
                if lines[j].strip().startswith("/--"):
                    break
                j -= 1
            if re.search(r"@\[[^\]]*\b(simp|grind)\b", attrs):
                continue
            block = [strip_line_comment(line)]
            k = i + 1
            while k < len(lines) and lines[k].strip() and lines[k][:1] in (" ", "\t"):
                block.append(strip_line_comment(lines[k]))
                k += 1
            joined = " ".join(block)
            pm = re.search(r":=\s*by\b(.*)$", joined)
            if not pm:
                continue
            proof_lines = [b for b in block if b.strip()]
            proof = pm.group(1).strip()
            idx_by = next((n for n, b in enumerate(block) if re.search(r":=\s*by\b", b)), 0)
            tactic_lines = [b for b in block[idx_by + 1:] if b.strip()]
            if not re.match(r"^(simp|simpa)\b", proof) or ";" in proof or "<;>" in proof or len(tactic_lines) > 1:
                continue
            pat = re.compile(r"(?<![\w.'])" + re.escape(short) + r"(?![\w'])")
            consumers = 0
            for g, t2 in texts.items():
                for li, l2 in enumerate(t2.splitlines()):
                    if g == f and li == i:
                        continue
                    if pat.search(strip_line_comment(l2)):
                        consumers += 1
            if consumers == 0:
                try:
                    out = run_git(["grep", "-n", "-w", "-F", short, "--", "*.lean"], root)
                    own = f"{rel}:{i + 1}:"
                    consumers = sum(1 for l3 in out.splitlines() if l3.strip() and not l3.startswith(own))
                except Exception:
                    pass
            if consumers == 0:
                warnings.append(
                    f"{rel}:{i + 1}: [reuse] '{name}' is a trivial 'by {proof.split()[0]}' lemma with 0 consumers "
                    f"(not @[simp]/@[grind]/_def) - reviewers flag these as redundant composites; delete or justify"
                )
        # (b) repeated inline simp/rw chains
        counts: dict[str, list[int]] = {}
        flat = "\n".join(strip_line_comment(l) for l in lines)
        if True:
            for cm in INLINE_CALL_RE.finditer(flat):
                i = flat.count("\n", 0, cm.start())
                args = [a.strip() for a in cm.group(2).split(",") if a.strip()]
                if len(args) < 2:
                    continue
                norm = lambda x: re.sub(r"\s+", " ", x)
                key = norm(cm.group(1)) + " [" + ", ".join(norm(a) for a in args) + "]"
                counts.setdefault(key, []).append(i + 1)
        for key, lns in counts.items():
            if len(lns) >= 3:
                warnings.append(
                    f"{rel}: [proof-quality] identical '{key}' appears {len(lns)}x (lines "
                    + ", ".join(map(str, lns[:8])) + ("..." if len(lns) > 8 else "")
                    + ") - extract a private helper lemma"
                )
    return warnings




MATHLIB_ROOT = Path("/home/box/lean-cache/TauCeti-lake/packages/mathlib/Mathlib")
GENERIC_MATHLIB_PREFIXES = (
    "tsum_", "finsum_", "finset_", "ennreal_", "nnreal_", "sym2_",
    "isup_", "iinf_", "sum_", "set_", "filter_", "tendsto_", "measure_",
)
SKIP_COMMON_NAMES = {
    "mk", "ext", "symm", "refl", "trans", "zero", "one", "add", "mul", "neg",
    "sub", "inv", "div", "map", "bind", "pure", "val", "coe", "def", "eq",
    "le", "lt", "ge", "gt", "mem", "empty", "univ", "union", "inter", "diff",
    "compl", "subset", "card", "length", "size", "norm", "dist", "supp",
    "support", "carrier", "toFun", "invFun", "left_inv", "right_inv",
}


def check_reuse_duplicates(
    touched_decls: list[dict], changed: list[Path], root: Path
) -> list[str]:
    """Scan TauCeti/ and local Mathlib for duplicate declaration names & Mathlib-domain private helpers."""
    warnings: list[str] = []
    if not touched_decls:
        return warnings

    changed_rels = {f.relative_to(root).as_posix() for f in changed}
    by_leaf: dict[str, list[dict]] = {}
    for d in touched_decls:
        leaf = d["name"].rsplit(".", 1)[-1]
        if len(leaf) < 5 or leaf in SKIP_COMMON_NAMES:
            continue
        by_leaf.setdefault(leaf, []).append(d)
        if d["private"] and d["kind"] in ("theorem", "lemma"):
            low = leaf.lower()
            if any(low.startswith(pref) for pref in GENERIC_MATHLIB_PREFIXES):
                warnings.append(
                    f"{d['file']}:{d['line']}: [reuse] private helper '{d['name']}' has a generic "
                    f"Mathlib-domain name; grep {MATHLIB_ROOT} before keeping it"
                )

    if not by_leaf:
        return warnings

    names_alt = "|".join(re.escape(n) for n in sorted(by_leaf.keys()))
    decl_pat = (
        r"^[ \t]*(?:(?:private|protected|noncomputable|scoped|local)[ \t]+)*"
        r"(?:def|abbrev|structure|class|inductive|theorem|lemma)[ \t]+"
        r"(?:[A-Za-z0-9_'.]+\.)?(" + names_alt + r")\b"
    )

    def _scan_dir(search_root: Path, label: str, skip_rels: set[str]) -> dict[str, list[str]]:
        hits: dict[str, list[str]] = {}
        if not search_root.exists():
            return hits
        pr = subprocess.run(
            ["rg", "-n", "--no-heading", "-i", "-g", "*.lean", "-e", decl_pat, str(search_root)],
            capture_output=True, text=True,
        )
        if pr.returncode not in (0, 1):
            return hits
        leaf_low_map = {k.lower(): k for k in by_leaf}
        for line in pr.stdout.splitlines():
            parts = line.split(":", 2)
            if len(parts) < 3:
                continue
            fpath, lno, text = parts
            try:
                rel = Path(fpath).relative_to(root).as_posix() if label == "TauCeti" else (
                    "Mathlib/" + Path(fpath).relative_to(search_root).as_posix()
                )
            except Exception:
                rel = fpath
            if rel in skip_rels:
                continue
            m = re.search(
                r"\b(?:def|abbrev|structure|class|inductive|theorem|lemma)\s+(?:[A-Za-z0-9_'.]+\.)?([A-Za-z_][A-Za-z0-9_']*)",
                text,
            )
            if not m:
                continue
            matched_leaf = m.group(1)
            orig = leaf_low_map.get(matched_leaf.lower())
            if orig:
                hits.setdefault(orig, []).append(f"{rel}:{lno}")
        return hits

    tau_hits = _scan_dir(root / "TauCeti", "TauCeti", changed_rels)
    mathlib_root = root / ".lake/packages/mathlib/Mathlib"
    if not mathlib_root.exists():
        mathlib_root = MATHLIB_ROOT
    math_hits = _scan_dir(mathlib_root, "Mathlib", set())

    for leaf, decls in sorted(by_leaf.items()):
        th = tau_hits.get(leaf, [])
        mh = math_hits.get(leaf, [])
        if not th and not mh:
            continue
        for d in decls:
            locs = []
            if th:
                locs.append("TauCeti: " + ", ".join(th[:3]) + (f" (+{len(th)-3})" if len(th) > 3 else ""))
            if mh:
                locs.append("Mathlib: " + ", ".join(mh[:3]) + (f" (+{len(mh)-3})" if len(mh) > 3 else ""))
            warnings.append(
                f"{d['file']}:{d['line']}: [reuse] '{d['name']}' matches existing declaration(s) in "
                + "; ".join(locs) + " — check for reuse/duplication!"
            )
    return warnings




def check_bochner_junk_predicates(
    touched_decls: list[dict], changed: list[Path], root: Path
) -> list[str]:
    """[correctness] Hard-fail any Prop-valued def whose body asserts a Bochner integral
    equality (e.g. distributional/weak PDE predicates using integral = ...) without requiring
    LocallyIntegrable or Integrable, since Lean's Bochner integral returns junk value 0
    for non-integrable functions."""
    errors: list[str] = []
    file_lines: dict[str, list[str]] = {}
    for f in changed:
        rel = f.relative_to(root).as_posix()
        file_lines[rel] = f.read_text(encoding='utf-8').splitlines()

    decls_by_file: dict[str, list[dict]] = {}
    for d in touched_decls:
        decls_by_file.setdefault(d['file'], []).append(d)

    bochner_eq_re = re.compile(r'∫(?!⁻)\s+[^\n]*=')
    integrability_re = re.compile(r'\b(?:LocallyIntegrable\w*|Integrable\w*|MemLp|L1|Lp)\b')

    for rel, fdecls in decls_by_file.items():
        lines = file_lines.get(rel, [])
        if not lines:
            continue
        fdecls_sorted = sorted(fdecls, key=lambda x: x['line'])
        for idx, d in enumerate(fdecls_sorted):
            if d['kind'] not in ('def', 'abbrev'):
                continue
            start_i = max(0, d['line'] - 1)
            end_i = (
                fdecls_sorted[idx + 1]['line'] - 1
                if idx + 1 < len(fdecls_sorted)
                else len(lines)
            )
            body_text = '\n'.join(strip_line_comment(l) for l in lines[start_i:end_i])
            if not re.search(r':\s*Prop\s*:=', body_text):
                continue
            if bochner_eq_re.search(body_text) and not integrability_re.search(body_text):
                errors.append(
                    f"{rel}:{d['line']}: [correctness/bochner-junk-predicate] Prop-valued def '{d['name']}' "
                    f"asserts a Bochner integral equality without requiring "
                    f"LocallyIntegrable or Integrable — non-integrable functions satisfy it vacuously "
                    f"via Bochner junk value 0"
                )
    return errors


def check_manual_stdlib_reimplementation(
    touched_decls: list[dict], changed: list[Path], root: Path
) -> list[str]:
    """[reuse] Broad class-level hard checks against manually re-proving standard Mathlib/TauCeti
    theorems (Finset sum/prod limit/regularity inductions, bounded-below CLM invertibility via
    AntilipschitzWith + ofBijective, manual polynomial homogenization sums)."""
    errors: list[str] = []
    if not touched_decls:
        return errors

    by_file_lines: dict[str, list[str]] = {}
    for f in changed:
        rel = f.relative_to(root).as_posix()
        by_file_lines[rel] = f.read_text(encoding="utf-8").splitlines()

    decls_by_file: dict[str, list[dict]] = {}
    for d in touched_decls:
        decls_by_file.setdefault(d["file"], []).append(d)

    finset_prop_re = re.compile(
        r"\b(?:Tendsto|Continuous|ContinuousOn|ContinuousAt|ContinuousWithinAt|"
        r"Differentiable|DifferentiableOn|DifferentiableAt|Measurable|AEMeasurable|"
        r"StronglyMeasurable|Integrable)\b"
    )
    finset_ind_re = re.compile(r"\bFinset\.(?:induction_on|cons_induction)\b")
    finset_agg_re = re.compile(r"∑|∏|\bFinset\.(?:sum|prod)\b")
    homog_sum_re = re.compile(
        r"∑\s*([A-Za-z_]\w*)\s*∈\s*Finset\.range\s*\([^)]*\+\s*1\)[^\n]*"
        r"(?:\n[^\n]*){0,4}\.coeff\s+\1\b[^\n]*(?:\n[^\n]*){0,3}\^\s*\1\b"
        r"[^\n]*(?:\n[^\n]*){0,3}\^\s*\([^)]*-\s*\1\)"
    )

    for rel, fdecls in decls_by_file.items():
        lines = by_file_lines.get(rel, [])
        if not lines:
            continue
        fdecls_sorted = sorted(fdecls, key=lambda x: x["line"])
        for idx, d in enumerate(fdecls_sorted):
            start = max(0, d["line"] - 1)
            end = fdecls_sorted[idx + 1]["line"] - 1 if idx + 1 < len(fdecls_sorted) else len(lines)
            chunk = "\n".join(strip_line_comment(l) for l in lines[start:end])

            # Class 1: Manual Finset induction for Tendsto/Continuous/Differentiable/Measurable/Integrable of sum/prod
            if finset_ind_re.search(chunk) and finset_prop_re.search(chunk) and finset_agg_re.search(chunk):
                errors.append(
                    f"{rel}:{d['line']}: [reuse/finset-induction] '{d['name']}' manually inducts on a Finset "
                    f"to prove a limit/regularity property of a finite sum/product — use Mathlib's "
                    f"tendsto_finsetSum, continuous_finset_sum, DifferentiableOn.sum, "
                    f"Finset.measurable_sum, integrable_finset_sum, etc."
                )

            # Class 2: Manual bounded-below CLM invertibility via AntilipschitzWith + ContinuousLinearEquiv.ofBijective
            if (
                rel != "TauCeti/Analysis/InnerProductSpace/Adjoint.lean"
                and "AntilipschitzWith" in chunk
                and "ContinuousLinearEquiv.ofBijective" in chunk
            ):
                errors.append(
                    f"{rel}:{d['line']}: [reuse/clm-invertibility] '{d['name']}' manually reconstructs "
                    f"bounded-below CLM invertibility via AntilipschitzWith + ContinuousLinearEquiv.ofBijective "
                    f"— reuse ContinuousLinearMap.isUnit_and_norm_ringInverse_le_of_forall_norm_le or "
                    f"bijective_iff_dense_range_and_antilipschitz"
                )

            # Class 3: Manual polynomial homogenization sum
            if homog_sum_re.search(chunk):
                errors.append(
                    f"{rel}:{d['line']}: [reuse/manual-homogenize] '{d['name']}' manually expands a "
                    f"homogenized polynomial sum — reuse Polynomial.homogenize and Polynomial.eval_homogenize"
                )

    return errors


def check_new_rubric_guards(
    changed: list[Path], touched_decls: list[dict], all_decls: list[dict], root: Path
) -> list[str]:
    """Catch reuse, api-design, placement, and documentation issues learned from PR #64116."""
    warnings: list[str] = []
    by_file_text: dict[str, str] = {}
    for f in changed:
        rel = f.relative_to(root).as_posix()
        by_file_text[rel] = f.read_text(encoding="utf-8")

    # 1. [reuse] inline tsum splitting (if x ∈ S then ... else 0) & manual exhaustion cofinality
    tsum_ite_re = re.compile(r"∑'.*if\s+\S+\s*∈\s*\S+\s+then", re.S)
    for rel, text in by_file_text.items():
        lines = text.splitlines()
        for idx, line in enumerate(lines, 1):
            code = strip_line_comment(line)
            if "∑'" in code and "if " in code and " ∈ " in code and " then " in code:
                warnings.append(
                    f"{rel}:{idx}: [reuse] inline '∑' ... if ... ∈ S then ...' splitting — "
                    f"prefer `sum_add_tsum_compl` + `_root_.tsum_subtype` over manual indicator splitting"
                )
            if re.search(r"\bdef\s+graphBall\b|\bgraphBall_mono", code):
                warnings.append(
                    f"{rel}:{idx}: [reuse] custom `graphBall` — use Mathlib's "
                    f"`SimpleGraph.finite_ball` + `ball_mono` instead"
                )
        # Check for manual exhaustion cofinality (hcover + exists N0, forall n >= N0)
        if "hcover" in text and re.search(r"∃\s*\w+,\s*∀\s*\w+,\s*\w+\s*≤\s*\w+\s*→", text):
            warnings.append(
                f"{rel}: [reuse] manual exhaustion cofinality (`∃ N, ∀ n ≥ N` with `hcover`) — "
                f"check if `hmono.tendsto_atTop_finset hcover` + `tendsto_atTop_iSup`/`tendsto_atTop_ciSup` applies"
            )

    # 2. [placement] private def constructing a core domain structure outside Basic.lean/Defs.lean
    core_struct_re = re.compile(
        r":\s*(?:TauCeti\.)?(?:ElectricalNetwork|SimpleGraph|Measure|PseudoMetricSpace|"
        r"MetricSpace|NormedSpace|ContinuousLinearMap|LinearMap|Submodule|Filter|TopologicalSpace)\b"
    )
    for d in touched_decls:
        if d["private"] and d["kind"] in ("def", "abbrev"):
            fname = Path(d["file"]).name
            if fname not in ("Basic.lean", "Defs.lean"):
                text = by_file_text.get(d["file"], "")
                lines = text.splitlines()
                hdr = " ".join(lines[max(0, d["line"] - 1):min(len(lines), d["line"] + 4)])
                if core_struct_re.search(hdr):
                    warnings.append(
                        f"{d['file']}:{d['line']}: [placement] private def '{d['name']}' constructs a core "
                        f"domain structure inside `{fname}` — consider moving it to `Basic.lean` as public API"
                    )

    # 3. [api-design] public energy/functional/maximal defs missing basic zero/const/scaling API
    api_def_re = re.compile(
        r"(Energy|Norm|SemiNorm|Functional|MaximalFunction|Oscillation|Resistance|Capacity)$"
    )
    all_names = {d["name"].rsplit(".", 1)[-1] for d in all_decls if not d["private"]}
    for d in touched_decls:
        if not d["private"] and d["kind"] in ("def", "abbrev"):
            leaf = d["name"].rsplit(".", 1)[-1]
            if api_def_re.search(leaf):
                companions = [
                    n for n in all_names
                    if n.startswith(leaf + "_") and any(
                        tok in n for tok in ("zero", "const", "smul", "mul", "add", "scale")
                    )
                ]
                if not companions:
                    warnings.append(
                        f"{d['file']}:{d['line']}: [api-design] public def '{d['name']}' has no basic "
                        f"zero/const/scaling companion lemmas (`{leaf}_zero`, `{leaf}_const`, `{leaf}_smul`, etc.)"
                    )

    # 4. [api-design] public `exists_*` theorem hiding a concrete private construction
    priv_by_file: dict[str, set[str]] = {}
    for d in all_decls:
        if d["private"]:
            priv_by_file.setdefault(d["file"], set()).add(d["name"].rsplit(".", 1)[-1])
    for d in touched_decls:
        leaf = d["name"].rsplit(".", 1)[-1]
        if not d["private"] and d["kind"] in ("theorem", "lemma") and leaf.startswith("exists_"):
            text = by_file_text.get(d["file"], "")
            lines = text.splitlines()
            body = "\n".join(lines[max(0, d["line"] - 1):min(len(lines), d["line"] + d["body_lines"] + 5)])
            used_priv = [p for p in priv_by_file.get(d["file"], set()) if len(p) >= 6 and re.search(r"\b" + re.escape(p) + r"\b", body)]
            if len(used_priv) >= 2:
                warnings.append(
                    f"{d['file']}:{d['line']}: [api-design] public '{d['name']}' hides concrete private "
                    f"constructions ({', '.join(sorted(used_priv)[:3])}) behind an existential — consider "
                    f"exporting the explicit characterization theorem too"
                )

    # 5. [documentation] module docstring mentions a public theorem name while omitting key hypotheses
    hyp_stems = {
        "LocallyFinite": ("locally finite", "local finiteness", "locallyfinite"),
        "Connected": ("connect",),
        "Infinite": ("infinite",),
        "IsDoubling": ("doubling",),
        "CompleteSpace": ("complete",),
        "ProperSpace": ("proper",),
        "SecondCountableTopology": ("second countable", "second-countable"),
        "CompactSpace": ("compact",),
    }
    for rel, text in by_file_text.items():
        m_doc = re.search(r"/-!(.*?)-/", text, re.S)
        if not m_doc:
            continue
        mod_doc = m_doc.group(1).lower()
        lines = text.splitlines()
        for d in touched_decls:
            if d["file"] != rel or d["private"] or d["kind"] not in ("theorem", "lemma"):
                continue
            leaf = d["name"].rsplit(".", 1)[-1]
            if len(leaf) < 8 or leaf.lower() not in mod_doc:
                continue
            sig = " ".join(lines[max(0, d["line"] - 1):min(len(lines), d["line"] + 12)])
            sig = sig.split(":=")[0]
            missing = []
            for hkey, stems in hyp_stems.items():
                if re.search(r"\b" + hkey + r"\b", sig) and not any(st in mod_doc for st in stems):
                    missing.append(hkey)
            if missing:
                warnings.append(
                    f"{rel}:1: [documentation] module docstring mentions `{leaf}` but omits signature "
                    f"hypotheses ({', '.join(missing)}) — verify the module overview does not overclaim"
                )

    return warnings

MAIN_LAKE = Path("/workspace/tauceti/TauCeti/.lake")


def run_lean_typecheck(files: list[Path], root: Path) -> list[str]:
    """Run 'lake build <Module>' (with full lakefile linters) on TauCeti modules, else 'lake env lean'."""
    import time
    errs: list[str] = []
    lake = root / ".lake"
    if not lake.exists() and MAIN_LAKE.exists() and root.resolve() != MAIN_LAKE.parent.resolve():
        lake.symlink_to(MAIN_LAKE.resolve())
        print(f"[lean] symlinked {lake} -> {MAIN_LAKE.resolve()}")
    for f in files:
        t0 = time.time()
        rel = f.relative_to(root).as_posix() if f.is_relative_to(root) else str(f)
        if rel.startswith("TauCeti/") and rel.endswith(".lean"):
            mod = rel[:-5].replace("/", ".")
            cmd = ["lake", "build", mod]
        else:
            cmd = ["lake", "env", "lean", str(f)]
        import fcntl, os
        slot_fd = None
        while slot_fd is None:
            for slot in (0, 1):
                fd = os.open(f"/tmp/tauceti-lean-slot-{slot}.lock", os.O_CREAT | os.O_RDWR, 0o666)
                try:
                    fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    slot_fd = fd
                    break
                except BlockingIOError:
                    os.close(fd)
            if slot_fd is None:
                time.sleep(2.0)
        try:
            pr = subprocess.run(cmd, cwd=root, capture_output=True, text=True)
        finally:
            fcntl.flock(slot_fd, fcntl.LOCK_UN)
            os.close(slot_fd)
        dt = time.time() - t0
        out = (pr.stdout + pr.stderr).strip()
        warn = "warning:" in out
        status = "FAIL" if pr.returncode != 0 else ("WARN" if warn else "OK")
        print(f"[lean] {status} {rel} ({dt:.1f}s) [{' '.join(cmd)}]")
        if out:
            print("\n".join("    " + l for l in out.splitlines()[:40]))
        if pr.returncode != 0:
            errs.append(f"{rel}: [lean] {' '.join(cmd)} failed")
        elif warn:
            errs.append(f"{rel}: [lean] {' '.join(cmd)} emitted warnings (CI treats warnings as errors)")
    return errs



def _acquire_lean_slot() -> int:
    """Acquire one of the two shared Lean build/lint slots so parallel workers stay within RAM."""
    import fcntl, os, time
    while True:
        for slot in (0, 1):
            fd = os.open(f"/tmp/tauceti-lean-slot-{slot}.lock", os.O_CREAT | os.O_RDWR, 0o666)
            try:
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                return fd
            except BlockingIOError:
                os.close(fd)
        time.sleep(2.0)


def _find_cached_local_lint_py() -> Path | None:
    """Locate a locally cached TauCetiTools local_lint.py for offline fallback."""
    cache_root = Path.home() / ".cache/uv/archive-v0"
    if not cache_root.is_dir():
        return None
    matches = sorted(
        cache_root.glob("*/lib/python*/site-packages/tauceti_tools/assets/scripts/local_lint.py"),
        key=lambda p: p.stat().st_mtime,
        reverse=True,
    )
    return matches[0] if matches else None


def run_lean_env_lint(files: list[Path], root: Path) -> list[str]:
    """[env-lint] HARD: run Tau Ceti's scoped Lean environment linters + docstring scan
    (unusedArguments, docString, defsWithUnderscore, dupNamespace, simpNF, simpComm,
    unusedHavesSuffices, checkType, synTaut, structureInType, nolint allowlist, etc.)
    strictly on the PR's changed TauCeti modules."""
    import fcntl, os, tempfile, time
    errs: list[str] = []
    modules: list[str] = []
    for f in files:
        rel = f.relative_to(root).as_posix() if f.is_relative_to(root) else str(f)
        if rel.startswith("TauCeti/") and rel.endswith(".lean"):
            modules.append(rel[:-5].replace("/", "."))
    if not modules:
        return errs

    t0 = time.time()
    with tempfile.NamedTemporaryFile("w", prefix="tauceti-env-lint-", suffix=".txt", delete=False) as tf:
        tf.write("\n".join(modules) + "\n")
        mod_file = Path(tf.name)

    try:
        slot_fd = _acquire_lean_slot()
        try:
            cmd = [
                "uvx", "--from", "git+https://github.com/TauCetiProject/TauCetiTools@main",
                "tauceti-tools", "script", "local_lint.py", "--modules", str(mod_file),
            ]
            pr = subprocess.run(cmd, cwd=root, capture_output=True, text=True)
            # Offline fallback to cached TauCetiTools local_lint.py if uvx could not fetch
            if pr.returncode != 0 and ("Failed to resolve" in pr.stderr or "network" in pr.stderr.lower()):
                cached_script = _find_cached_local_lint_py()
                if cached_script is not None:
                    pr = subprocess.run(
                        [sys.executable, str(cached_script), "--modules", str(mod_file)],
                        cwd=root, capture_output=True, text=True,
                    )
        finally:
            fcntl.flock(slot_fd, fcntl.LOCK_UN)
            os.close(slot_fd)
    finally:
        try:
            mod_file.unlink()
        except OSError:
            pass

    dt = time.time() - t0
    out_lines = [l for l in (pr.stdout + "\n" + pr.stderr).splitlines() if l.strip()]
    summary = next((l for l in out_lines if l.startswith("local-lint: checked ")), "")
    status = "OK" if pr.returncode == 0 else "FAIL"
    print(f"[env-lint] {status} {len(modules)} module(s) ({dt:.1f}s){' — ' + summary if summary else ''}")
    if pr.returncode != 0:
        viol_lines = [
            l for l in pr.stdout.splitlines()
            if l.strip()
            and not l.startswith("local-lint: checked ")
            and not l.startswith("local-lint: compiling ")
            and not l.startswith("✔ ")
            and not l.startswith("⚠ ")
            and not l.startswith("Build completed")
        ]
        for vl in viol_lines[:30]:
            print("    " + vl)
        if viol_lines:
            for vl in viol_lines:
                errs.append(f"[env-lint] {vl.strip()}")
        else:
            tail = (pr.stderr or pr.stdout).strip().splitlines()[-1:] or ["unknown failure"]
            errs.append(f"[env-lint] local_lint.py failed (exit {pr.returncode}): {tail[0]}")
    return errs


_SELF_PR: int | None = None


def _get_open_prs() -> list[dict]:
    """Open PRs, excluding the PR being fixed (--self-pr), whose own head must not count as a stack."""
    return [p for p in _get_open_prs_raw() if _SELF_PR is None or p.get("number") != _SELF_PR]


def _get_open_prs_raw() -> list[dict]:
    """Fetch (and 60s-cache) all open Tau Ceti PRs by journeyseeker29-dotcom."""
    import json, time
    cache_path = Path("/tmp/tauceti-open-prs-cache.json")
    try:
        if cache_path.exists() and (time.time() - cache_path.stat().st_mtime) < 60:
            data = json.loads(cache_path.read_text(encoding="utf-8"))
            if isinstance(data, list):
                return data
    except Exception:
        pass
    try:
        pr = subprocess.run(
            [
                "gh", "pr", "list", "--repo", "TauCetiProject/TauCeti",
                "--author", "journeyseeker29-dotcom", "--state", "open",
                "--limit", "100",
                "--json", "number,headRefName,headRefOid,files",
            ],
            capture_output=True, text=True, timeout=15,
        )
        if pr.returncode == 0 and pr.stdout.strip():
            open_prs = json.loads(pr.stdout)
            try:
                cache_path.write_text(json.dumps(open_prs), encoding="utf-8")
            except Exception:
                pass
            return open_prs
    except Exception:
        pass
    return []


def check_no_stack(changed: list[Path], root: Path, base: str) -> list[str]:
    """Hard-fail if this branch stacks on or overlaps files with any other open Tau Ceti PR."""
    errs: list[str] = []
    open_prs = _get_open_prs()
    if not open_prs:
        return errs

    cur_branch = run_git(["rev-parse", "--abbrev-ref", "HEAD"], root).strip()
    changed_rel = {f.relative_to(root).as_posix() for f in changed}
    # Also include all files changed vs origin/main so `--base <other>` cannot hide stacked files
    try:
        r_main = subprocess.run(
            ["git", "diff", "--name-only", "origin/main...HEAD"],
            cwd=root, capture_output=True, text=True,
        )
        if r_main.returncode == 0:
            for line in r_main.stdout.splitlines():
                line = line.strip()
                if line.endswith(".lean") or line.startswith("TauCeti/"):
                    changed_rel.add(line)
    except Exception:
        pass

    for item in open_prs:
        num = item.get("number")
        href = item.get("headRefName", "")
        hoid = item.get("headRefOid", "")
        if href and href == cur_branch:
            continue
        # 1. Ancestor-head check (exact mirror of tauceti-no-stack:v1)
        if hoid:
            anc = subprocess.run(
                ["git", "merge-base", "--is-ancestor", hoid, "HEAD"],
                cwd=root, capture_output=True, text=True,
            )
            if anc.returncode == 0:
                errs.append(
                    f"[no-stack] HEAD contains unmerged commit {hoid[:12]} from open PR #{num} ({href}); "
                    f"Tau Ceti auto-closes stacked PRs (tauceti-no-stack). Branch directly off origin/main instead."
                )
        # 2. Overlapping TauCeti/ or .lean files check
        pr_files = {
            f.get("path", "") for f in (item.get("files") or [])
            if f.get("path", "").endswith(".lean") or f.get("path", "").startswith("TauCeti/")
        }
        overlap = sorted(changed_rel & pr_files)
        if overlap:
            errs.append(
                f"[no-stack] Branch touches {len(overlap)} file(s) already in open PR #{num} ({href}): "
                + ", ".join(overlap[:5])
                + ". Wait for PR #" + str(num) + " to merge or remove overlapping files."
            )
    return errs


DECL_FQ_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?"
    r"(?:(?:noncomputable|protected|public|partial|unsafe|scoped|local)\s+)*"
    r"(theorem|lemma|def|abbrev|opaque|structure|class|inductive|instance)\s+([^\s(\[{:]+)"
)


def _fq_decls(text: str) -> dict[str, int]:
    """Map fully-qualified public declaration name -> 1-based line, tracking namespace/section
    blocks while skipping block/line comments and private declarations."""
    out: dict[str, int] = {}
    stack: list[tuple[str, list[str]]] = []
    in_block_comment = False
    for i, raw in enumerate(text.split("\n")):
        if in_block_comment:
            if "-/" in raw:
                in_block_comment = False
            continue
        if "/-" in raw:
            before, after = raw.split("/-", 1)
            if "-/" not in after:
                in_block_comment = True
            line = strip_line_comment(before)
        else:
            line = strip_line_comment(raw)
        if not line.strip():
            continue
        m = re.match(r"^\s*namespace\s+(\S+)", line)
        if m:
            stack.append(("ns", m.group(1).split(".")))
            continue
        m = re.match(r"^\s*section\b", line)
        if m:
            stack.append(("sec", []))
            continue
        m = re.match(r"^\s*end\b", line)
        if m and stack:
            stack.pop()
            continue
        if re.match(r"^\s*private\b", line):
            continue
        m = DECL_FQ_RE.match(line)
        if m and m.group(1) != "instance":
            prefix = [x for k, parts in stack if k == "ns" for x in parts]
            out[".".join(prefix + [m.group(2)])] = i + 1
    return out


def _git_show_text(ref_path: str, root: Path) -> str | None:
    try:
        pr = subprocess.run(
            ["git", "show", ref_path],
            cwd=root, capture_output=True, text=True, timeout=10,
        )
        if pr.returncode == 0:
            return pr.stdout
    except Exception:
        pass
    return None


def check_namespace_collisions(changed: list[Path], root: Path) -> list[str]:
    """[namespace-collision] HARD: a new public declaration whose fully-qualified name already exists
    in another TauCeti file (or twice across changed files in this PR), which would break the
    all-imports build."""
    errors: list[str] = []
    changed_set = {f.resolve() for f in changed}
    mine: dict[str, tuple[str, int]] = {}
    for f in changed:
        if f.suffix == ".lean":
            rel = f.relative_to(root).as_posix()
            for n, ln in _fq_decls(f.read_text(encoding="utf-8")).items():
                if n in mine:
                    prev_rel, prev_ln = mine[n]
                    errors.append(
                        f"{rel}:{ln}: [namespace-collision] '{n}' also declared at "
                        f"{prev_rel}:{prev_ln} within this PR — rename or move into a sub-namespace"
                    )
                else:
                    mine[n] = (rel, ln)
    if not mine:
        return errors
    for g in (root / "TauCeti").rglob("*.lean"):
        if g.resolve() in changed_set:
            continue
        try:
            t = g.read_text(encoding="utf-8")
        except Exception:
            continue
        for n, ln in _fq_decls(t).items():
            if n in mine:
                rel, mln = mine[n]
                errors.append(
                    f"{rel}:{mln}: [namespace-collision] '{n}' already declared at "
                    f"{g.relative_to(root).as_posix()}:{ln} — rename or move into a sub-namespace"
                )
    return errors


def check_cross_pr_name_collisions(changed: list[Path], root: Path, base: str) -> list[str]:
    """[cross-pr-name-collision] HARD: a newly added public declaration in this PR shares a
    fully-qualified name with a declaration added in another open PR by journeyseeker29-dotcom
    (prevents parallel-PR merge clashes like Layer 9 vs Layer 13 'dyadicAverage')."""
    import base64, json
    errors: list[str] = []
    open_prs = _get_open_prs()
    if not open_prs:
        return errors

    cur_branch = run_git(["rev-parse", "--abbrev-ref", "HEAD"], root).strip()
    mine_new: dict[str, tuple[str, int]] = {}
    for f in changed:
        if f.suffix != ".lean":
            continue
        rel = f.relative_to(root).as_posix()
        cur_decls = _fq_decls(f.read_text(encoding="utf-8"))
        base_text = _git_show_text(f"{base}:{rel}", root)
        base_decls = _fq_decls(base_text) if base_text is not None else {}
        for n, ln in cur_decls.items():
            if n not in base_decls:
                mine_new[n] = (rel, ln)
    if not mine_new:
        return errors

    decls_cache_path = Path("/tmp/tauceti-open-prs-decls-cache.json")
    decls_cache: dict[str, dict] = {}
    try:
        if decls_cache_path.exists():
            loaded = json.loads(decls_cache_path.read_text(encoding="utf-8"))
            if isinstance(loaded, dict):
                decls_cache = loaded
    except Exception:
        decls_cache = {}
    cache_dirty = False

    for item in open_prs:
        num = item.get("number")
        href = item.get("headRefName", "")
        hoid = item.get("headRefOid", "")
        if not hoid or (href and href == cur_branch):
            continue
        pr_lean_files = [
            f.get("path", "") for f in (item.get("files") or [])
            if f.get("path", "").startswith("TauCeti/") and f.get("path", "").endswith(".lean")
        ]
        if not pr_lean_files:
            continue

        cached = decls_cache.get(hoid)
        if isinstance(cached, dict) and isinstance(cached.get("decls"), dict):
            other_decls = cached["decls"]
        else:
            from concurrent.futures import ThreadPoolExecutor

            def _fetch_one(pr_rel: str) -> tuple[str, str | None]:
                txt = _git_show_text(f"{hoid}:{pr_rel}", root)
                if txt is None:
                    try:
                        api = subprocess.run(
                            [
                                "gh", "api",
                                f"repos/journeyseeker29-dotcom/TauCeti/contents/{pr_rel}?ref={hoid}",
                                "--jq", ".content",
                            ],
                            capture_output=True, text=True, timeout=15,
                        )
                        if api.returncode == 0 and api.stdout.strip():
                            txt = base64.b64decode(api.stdout.strip()).decode("utf-8", errors="replace")
                    except Exception:
                        txt = None
                return pr_rel, txt

            other_decls = {}
            with ThreadPoolExecutor(max_workers=min(8, len(pr_lean_files))) as pool:
                for pr_rel, content in pool.map(_fetch_one, pr_lean_files):
                    if content is None:
                        continue
                    base_text = _git_show_text(f"{base}:{pr_rel}", root)
                    base_decls = _fq_decls(base_text) if base_text is not None else {}
                    for n, ln in _fq_decls(content).items():
                        if n not in base_decls:
                            other_decls[n] = [pr_rel, ln]
            decls_cache[hoid] = {"number": num, "branch": href, "decls": other_decls}
            cache_dirty = True

        for n, (rel, mln) in mine_new.items():
            if n in other_decls:
                o_rel, o_ln = other_decls[n]
                errors.append(
                    f"{rel}:{mln}: [cross-pr-name-collision] '{n}' is also added in open PR #{num} "
                    f"({href}) at {o_rel}:{o_ln} — rename or move into a distinct sub-namespace"
                )

    if cache_dirty:
        active_oids = {item.get("headRefOid", "") for item in open_prs if item.get("headRefOid")}
        pruned = {k: v for k, v in decls_cache.items() if k in active_oids}
        try:
            decls_cache_path.write_text(json.dumps(pruned), encoding="utf-8")
        except Exception:
            pass

    return errors


def check_fresh_base(root: Path, base: str) -> list[str]:
    """[fresh-base] HARD: run zero-side-effect 'git merge-tree --write-tree <base> HEAD'
    and hard-fail if HEAD has any merge conflict against <base>."""
    try:
        pr = subprocess.run(
            ["git", "merge-tree", "--write-tree", base, "HEAD"],
            cwd=root, capture_output=True, text=True, timeout=30,
        )
    except Exception:
        return []
    if pr.returncode == 1:
        conflict_files: list[str] = []
        for line in pr.stdout.splitlines():
            m = re.search(r"CONFLICT \([^)]*\): Merge conflict in (.+)", line)
            if m:
                conflict_files.append(m.group(1).strip())
            else:
                m2 = re.search(r"CONFLICT \([^)]*\): (.+)", line)
                if m2:
                    conflict_files.append(m2.group(1).strip())
        detail = ", ".join(dict.fromkeys(conflict_files)) if conflict_files else "merge conflict detected"
        return [
            f"[fresh-base] HEAD has merge conflict(s) against '{base}' ({detail}) — "
            f"merge or rebase onto '{base}' before pushing"
        ]
    return []


_IMPORT_TAUCETI_RE = re.compile(
    r"^\s*(?:(?:public|meta)\s+)*import\s+(TauCeti\.[A-Za-z0-9_.]+)", re.M
)
_PUB_DEF_LINE_RE = re.compile(
    r"^\s*(?:(?:public|protected|noncomputable|unsafe|partial|scoped|local|meta)\s+)*"
    r"(def|abbrev|opaque|structure|class|inductive)\s+([A-Za-z_][A-Za-z0-9_'.]*)"
)


def _extract_tauceti_import_rels(text: str) -> list[str]:
    clean = strip_comments(text)
    return [m.replace(".", "/") + ".lean" for m in _IMPORT_TAUCETI_RE.findall(clean)]


def _extract_public_defs_from_file(path: Path) -> set[str]:
    """Return short and TauCeti-relative names of public defs/structures/classes/inductives/abbrevs."""
    try:
        text = path.read_text(encoding="utf-8")
    except Exception:
        return set()
    names: set[str] = set()
    stack: list[tuple[str, list[str]]] = []
    in_block = False
    for raw in text.splitlines():
        if in_block:
            if "-/" in raw:
                in_block = False
            continue
        if "/-" in raw:
            before, after = raw.split("/-", 1)
            if "-/" not in after:
                in_block = True
            line = strip_line_comment(before)
        else:
            line = strip_line_comment(raw)
        if not line.strip():
            continue
        m_ns = re.match(r"^\s*namespace\s+(\S+)", line)
        if m_ns:
            stack.append(("ns", m_ns.group(1).split(".")))
            continue
        if re.match(r"^\s*section\b", line):
            stack.append(("sec", []))
            continue
        if re.match(r"^\s*end\b", line) and stack:
            stack.pop()
            continue
        if re.match(r"^\s*private\b", line):
            continue
        m_def = _PUB_DEF_LINE_RE.match(line)
        if m_def:
            raw_name = m_def.group(2)
            leaf = raw_name.split(".")[-1]
            if len(leaf) >= 3 and leaf != "_root_":
                names.add(leaf)
            prefix = [x for k, parts in stack if k == "ns" for x in parts]
            fq = ".".join(prefix + [raw_name])
            rel_fq = fq[len("TauCeti."):] if fq.startswith("TauCeti.") else fq
            if len(rel_fq) >= 3:
                names.add(rel_fq)
    return names


def _transitive_tauceti_imports(
    mod_rel: str, root: Path, direct_cache: dict[str, list[str]], trans_cache: dict[str, set[str]]
) -> set[str]:
    if mod_rel in trans_cache:
        return trans_cache[mod_rel]
    visited: set[str] = set()
    queue: list[str] = [mod_rel]
    while queue:
        cur = queue.pop()
        if cur not in direct_cache:
            p = root / cur
            if p.is_file():
                try:
                    direct_cache[cur] = _extract_tauceti_import_rels(p.read_text(encoding="utf-8"))
                except Exception:
                    direct_cache[cur] = []
            else:
                direct_cache[cur] = []
        for nxt in direct_cache[cur]:
            if nxt not in visited:
                visited.add(nxt)
                queue.append(nxt)
    trans_cache[mod_rel] = visited
    return visited


def check_placement_imported_type_only(
    changed: list[Path], all_decls: list[dict], root: Path, base: str
) -> list[str]:
    """[placement/imported-type-only] HARD: in a newly added TauCeti/*.lean file, a public
    theorem/lemma whose dot-notation prefix is an imported TauCeti type/predicate (or, in a file
    that introduces its own defs, a public lemma referencing only an imported TauCeti file's defs
    and zero local defs) belongs in that imported TauCeti file instead."""
    errors: list[str] = []
    direct_cache: dict[str, list[str]] = {}
    trans_cache: dict[str, set[str]] = {}
    defs_cache: dict[str, set[str]] = {}

    by_file: dict[str, list[dict]] = {}
    for d in all_decls:
        by_file.setdefault(d["file"], []).append(d)

    for f in changed:
        rel = f.relative_to(root).as_posix()
        if not rel.startswith("TauCeti/") or not rel.endswith(".lean") or rel == "TauCeti.lean":
            continue
        is_new = subprocess.run(
            ["git", "cat-file", "-e", f"{base}:{rel}"],
            cwd=root, capture_output=True,
        ).returncode != 0
        if not is_new:
            continue

        text = f.read_text(encoding="utf-8")
        lines = text.splitlines()
        imp_rels = _extract_tauceti_import_rels(text)
        if not imp_rels:
            continue

        imp_file_defs: dict[str, set[str]] = {}
        name_to_imp_files: dict[str, list[str]] = {}
        for imp_rel in imp_rels:
            imp_path = root / imp_rel
            if not imp_path.is_file():
                continue
            if imp_rel not in defs_cache:
                defs_cache[imp_rel] = _extract_public_defs_from_file(imp_path)
            dset = defs_cache[imp_rel]
            if dset:
                imp_file_defs[imp_rel] = dset
                for dn in dset:
                    name_to_imp_files.setdefault(dn, []).append(imp_rel)
        if not imp_file_defs:
            continue

        file_decls = by_file.get(rel, [])
        local_def_tokens: set[str] = set()
        for d in file_decls:
            if d["kind"] in ("def", "abbrev", "opaque", "structure", "class", "inductive"):
                local_def_tokens.add(d["name"])
                local_def_tokens.add(d["name"].split(".")[-1])
                fq = f"{d['enclosing_ns']}.{d['name']}" if d["enclosing_ns"] else d["name"]
                if fq.startswith("TauCeti."):
                    local_def_tokens.add(fq[len("TauCeti."):])

        local_notations: list[str] = []
        for m_not in re.finditer(
            r'^\s*(?:(?:scoped|local)\s+)?(?:notation|prefix|infixl|infixr|infix|postfix)\b[^"]*?"([^"]+)"',
            strip_comments(text), re.M,
        ):
            tok = m_not.group(1).strip()
            if len(tok) >= 2:
                local_notations.append(tok)

        for d in file_decls:
            if d["private"] or d["kind"] not in ("theorem", "lemma"):
                continue

            ctx = "\n".join(lines[max(0, d["line"] - 5): min(len(lines), d["line"] + 1)])
            if re.search(r"nolint[^\n]*\bplacement\b", ctx, re.I):
                continue

            hdr = d["header"]
            if any(re.search(rf"\b{re.escape(ld)}\b", hdr) for ld in local_def_tokens):
                continue
            if any(tok in hdr for tok in local_notations):
                continue

            mentioned_files: set[str] = set()
            for imp_rel, dset in imp_file_defs.items():
                if any(re.search(rf"\b{re.escape(dn)}\b", hdr) for dn in dset):
                    mentioned_files.add(imp_rel)

            full_name = f"{d['enclosing_ns']}.{d['name']}" if d["enclosing_ns"] else d["name"]
            rel_name = full_name[len("TauCeti."):] if full_name.startswith("TauCeti.") else full_name

            # Case A: dot-notation on an imported TauCeti type/predicate
            flagged = False
            if "." in rel_name:
                parts = rel_name.split(".")
                candidates = [parts[-2], ".".join(parts[:-1])]
                for cand in candidates:
                    if cand in local_def_tokens or cand not in name_to_imp_files:
                        continue
                    src_files = name_to_imp_files[cand]
                    if not local_def_tokens and any(Path(m).parent == Path(rel).parent for m in src_files):
                        flagged = True
                        break
                    for m in src_files:
                        trans = _transitive_tauceti_imports(m, root, direct_cache, trans_cache)
                        if all(m2 == m or m2 in trans for m2 in mentioned_files):
                            errors.append(
                                f"{rel}:{d['line']}: [placement/imported-type-only] public {d['kind']} "
                                f"'{d['name']}' uses dot-notation on imported TauCeti declaration "
                                f"'{cand}' (from '{m}') and references no definitions from '{rel}' — "
                                f"move it into '{m}' (or mark '-- nolint: placement' if intentional)"
                            )
                            flagged = True
                            break
                    if flagged:
                        break
            if flagged:
                continue

            # Case B: non-dot-notation public lemma in a new file that introduces local defs,
            # referencing only an upstream imported TauCeti file's defs and zero local defs
            if local_def_tokens and mentioned_files:
                for m in sorted(mentioned_files):
                    if Path(m).parent == Path(rel).parent:
                        continue
                    trans = _transitive_tauceti_imports(m, root, direct_cache, trans_cache)
                    if all(m2 == m or m2 in trans for m2 in mentioned_files):
                        errors.append(
                            f"{rel}:{d['line']}: [placement/imported-type-only] public {d['kind']} "
                            f"'{d['name']}' references imported TauCeti declarations from '{m}' "
                            f"and zero definitions from '{rel}' — move it into '{m}' "
                            f"(or mark '-- nolint: placement' if intentional)"
                        )
                        break

    return errors

def _lakefile_lean_options(root: Path) -> list[str]:
    """Parse the project-wide leanOptions from lakefile.toml / lakefile.lean into -D flags,
    so local checks run with exactly the linter and warningAsError settings CI enforces."""
    flags: list[str] = []
    toml = root / "lakefile.toml"
    if toml.exists():
        m = re.search(r"^leanOptions\s*=\s*\{(.*?)\}", toml.read_text(), re.M | re.S)
        if m:
            for k, v in re.findall(r"([\w.]+)\s*=\s*([^,}]+)", m.group(1)):
                flags.append(f"-D{k.strip()}={v.strip().strip(chr(34))}")
    else:
        lf = root / "lakefile.lean"
        if lf.exists():
            bt = chr(96)
            for k, v in re.findall(bt + r"([\w.]+),\s*(?:\.ofBool\s+|\.ofNat\s+)?\(?(\w+)\)?", lf.read_text()):
                flags.append(f"-D{k}={v}")
    if not any(f.startswith(("-DwarningAsError", "-Dweak.warningAsError")) for f in flags):
        flags.append("-DwarningAsError=true")
    return flags


_DIAG_RE = re.compile(r"^(\S+\.lean):(\d+):(\d+): (error|warning)(?:\([^)]*\))?: (.*)$")


def run_ci_linter_options_check(files: list[Path], root: Path) -> list[str]:
    """[ci-linter] HARD (class-level): re-elaborate every changed module from source with the
    lakefile's exact leanOptions (mathlibStandardSet incl. numericProjections, unusedVariables
    with analyzeTactics, header, warningAsError, ...) via lake env lean -D..., bypassing any cached
    or replayed build output, and report EVERY diagnostic as its own hard error, because CI
    treats every linter warning as an error."""
    import time
    flags = _lakefile_lean_options(root)
    errs: list[str] = []
    for f in files:
        rel = f.relative_to(root).as_posix() if f.is_relative_to(root) else str(f)
        if not rel.endswith(".lean"):
            continue
        t0 = time.time()
        pr = subprocess.run(["lake", "env", "lean", *flags, rel], cwd=root, capture_output=True, text=True)
        out = pr.stdout + pr.stderr
        diags = []
        for line in out.splitlines():
            m = _DIAG_RE.match(line.strip())
            if m:
                diags.append(f"{m.group(1)}:{m.group(2)}:{m.group(3)}: [ci-linter] {m.group(4)}: {m.group(5)[:160]}")
        print(f"[ci-linter] {'FAIL' if (diags or pr.returncode) else 'OK'} {rel} ({time.time()-t0:.1f}s, {len(diags)} diagnostics) flags={' '.join(flags)}")
        errs.extend(diags)
        if pr.returncode != 0 and not diags:
            errs.append(f"{rel}: [ci-linter] lake env lean exited {pr.returncode}: {out.strip()[:300]}")
    return errs





# ---------------------------------------------------------------------------
# Official TauCetiTools CI checks (wired directly from TauCetiProject/TauCetiTools)
# ---------------------------------------------------------------------------

def _find_tauceti_tools_scripts() -> Path | None:
    """Locate the cached TauCetiTools assets/scripts dir, populating uvx cache once if needed."""
    cache_root = Path.home() / ".cache/uv/archive-v0"
    def _scan() -> Path | None:
        if not cache_root.is_dir():
            return None
        matches = sorted(
            cache_root.glob("*/lib/python*/site-packages/tauceti_tools/assets/scripts"),
            key=lambda p: p.stat().st_mtime,
            reverse=True,
        )
        return matches[0] if matches else None

    found = _scan()
    if found is not None:
        return found
    subprocess.run(
        ["uvx", "--from", "git+https://github.com/TauCetiProject/TauCetiTools@main",
         "tauceti-tools", "--help"],
        capture_output=True, text=True, timeout=60,
    )
    return _scan()


def _tools_env(scripts_dir: Path) -> dict[str, str]:
    import os
    site_dir = scripts_dir.parents[2]  # .../site-packages
    env = dict(os.environ)
    prev = env.get("PYTHONPATH", "")
    env["PYTHONPATH"] = f"{site_dir}:{scripts_dir}" + (f":{prev}" if prev else "")
    return env


def _load_bib_keys(root: Path) -> set[str] | None:
    bib = root / "docbuild/docs/references.bib"
    if not bib.is_file():
        return None
    keys: set[str] = set()
    for m in re.finditer(r"(?m)^@\w+\s*\{\s*([^,\s]+)\s*,", bib.read_text(encoding="utf-8", errors="ignore")):
        keys.add(m.group(1).strip())
    return keys


def check_bors_staging(self_pr: int | None) -> list[str]:
    """[bors-staging] HARD (AGENTS.md): never push to a PR that has the bors-staging label."""
    if not self_pr:
        return []
    pr = subprocess.run(
        ["gh", "pr", "view", str(self_pr), "--repo", "TauCetiProject/TauCeti",
         "--json", "labels", "--jq", ".labels[].name"],
        capture_output=True, text=True, timeout=20,
    )
    if pr.returncode == 0:
        labels = {l.strip() for l in pr.stdout.splitlines() if l.strip()}
        if "bors-staging" in labels:
            return [
                f"[bors-staging] PR #{self_pr} has the 'bors-staging' label — DO NOT PUSH! "
                "Commits pushed during staging will not land with the batch (AGENTS.md)."
            ]
    return []


def run_official_source_checks(changed: list[Path], root: Path, base: str) -> list[str]:
    """Run Tau Ceti's official fast non-Lean CI source checks directly on changed files:
    - check_source_options.py (no set_option except whole-line doc.verso true, no metaprogramming/unsafe/nonlocal macros)
    - long_lines.py (<=100 chars with Verso exceptions)
    - verso_docstrings.py (Verso formatting traps that compile but render wrongly)
    - ci_git.pr_guards (3000/2000/2000 diff caps, 1250L new-file cap, UTF-8/no-control/mode-100644, path scope)
    - import-boundary (no TauCetiRoadmap/TauCetiReview), symlinks, deprecated_module, {cite} bib keys
    - check-expired-mathlib-shims.py (when shim manifest or Lake pins changed)
    """
    import tempfile
    errs: list[str] = []
    if not changed:
        return errs

    rel_paths = [
        f.relative_to(root).as_posix() if f.is_relative_to(root) else str(f)
        for f in changed
    ]

    # 1. Instant local guards: symlinks, import boundary, deprecated_module, {cite} bib keys
    bib_keys = _load_bib_keys(root)
    boundary_re = re.compile(r"(?m)^\s*(?:public\s+)?import\s+(?:TauCetiRoadmap|TauCetiReview)\b")
    depr_mod_re = re.compile(r"(?m)^\s*deprecated_module\b")
    cite_re = re.compile(r'\{cite\s+"([^"]+)"\}')
    for f, rel in zip(changed, rel_paths):
        if f.is_symlink():
            errs.append(f"{rel}: [ci/symlink] symlinked source file is rejected by Tau Ceti CI")
            continue
        if not f.is_file():
            continue
        txt = f.read_text(encoding="utf-8", errors="ignore")
        if boundary_re.search(txt):
            errs.append(f"{rel}: [ci/import-boundary] library source must not import TauCetiRoadmap or TauCetiReview")
        if depr_mod_re.search(txt):
            errs.append(f"{rel}: [ci/no-compat] 'deprecated_module' is forbidden (AGENTS.md: no backwards-compatibility shims)")
        if bib_keys is not None:
            for cm in cite_re.finditer(txt):
                key = cm.group(1)
                if key not in bib_keys:
                    errs.append(f"{rel}: [ci/bib] {{cite \"{key}\"}} not found in docbuild/docs/references.bib")

    scripts = _find_tauceti_tools_scripts()
    if scripts is None:
        return errs
    env = _tools_env(scripts)

    # 2. Official check_source_options.py
    cso = scripts / "check_source_options.py"
    if cso.is_file():
        pr = subprocess.run([sys.executable, str(cso), *rel_paths], cwd=root, env=env, capture_output=True, text=True)
        if pr.returncode != 0:
            for line in (pr.stdout + "\n" + pr.stderr).splitlines():
                if line.strip():
                    errs.append(f"[ci/source-options] {line.strip()}")

    # 3. Official long_lines.py
    ll = scripts / "long_lines.py"
    if ll.is_file():
        pr = subprocess.run([sys.executable, str(ll), *rel_paths], cwd=root, env=env, capture_output=True, text=True)
        if pr.returncode != 0:
            for line in (pr.stdout + "\n" + pr.stderr).splitlines():
                if line.strip():
                    errs.append(f"[ci/long-lines] {line.strip()}")

    # 4. Official verso_docstrings.py
    vd = scripts / "verso_docstrings.py"
    if vd.is_file():
        pr = subprocess.run([sys.executable, str(vd), *rel_paths], cwd=root, env=env, capture_output=True, text=True)
        if pr.returncode != 0:
            for line in (pr.stdout + "\n" + pr.stderr).splitlines():
                if line.strip():
                    errs.append(f"[ci/verso] {line.strip()}")

    # 5. Official ci_git.pr_guards on working tree vs merge-base
    lc = scripts / "local_checks.py"
    cg = scripts / "ci_git.py"
    if lc.is_file() and cg.is_file():
        mb = subprocess.run(["git", "merge-base", base, "HEAD"], cwd=root, capture_output=True, text=True)
        if mb.returncode == 0 and mb.stdout.strip():
            merge_base = mb.stdout.strip()
            snippet = (
                "import json, sys\n"
                "from pathlib import Path\n"
                "import ci_git, local_checks\n"
                "root = Path('.').resolve()\n"
                "head = local_checks.working_tree_commit(root)\n"
                "with ci_git.repository_reader(root) as rd:\n"
                "    res = ci_git.pr_guards(rd, sys.argv[1], head, lean_root='TauCeti')\n"
                "print(json.dumps({'additions': res['additions'], 'deletions': res['deletions'], "
                "'files': res['files'], 'violations': res['violations']}))\n"
            )
            pr = subprocess.run(
                [sys.executable, "-c", snippet, merge_base],
                cwd=root, env=env, capture_output=True, text=True, timeout=30,
            )
            if pr.returncode == 0 and pr.stdout.strip():
                import json
                try:
                    data = json.loads(pr.stdout.strip().splitlines()[-1])
                    for v in data.get("violations", []):
                        errs.append(f"[ci/pr-guards] {v}")
                except Exception:
                    pass

    # 6. Official check-expired-mathlib-shims.py when shim manifest or Lake pins are touched
    shim_script = scripts / "check-expired-mathlib-shims.py"
    if shim_script.is_file():
        diff_names = subprocess.run(
            ["git", "diff", "--name-only", f"{base}...HEAD", "--",
             "TauCeti/mathlib-shims.json", "lake-manifest.json", "lean-toolchain"],
            cwd=root, capture_output=True, text=True,
        ).stdout.splitlines()
        untracked_shim = subprocess.run(
            ["git", "status", "--porcelain", "--", "TauCeti/mathlib-shims.json"],
            cwd=root, capture_output=True, text=True,
        ).stdout.strip()
        if diff_names or untracked_shim:
            manifest = root / "TauCeti/mathlib-shims.json"
            if manifest.is_file():
                mb = subprocess.run(["git", "merge-base", base, "HEAD"], cwd=root, capture_output=True, text=True).stdout.strip()
                with tempfile.TemporaryDirectory(prefix="tauceti-shims-") as td:
                    td_path = Path(td)
                    cmd = [sys.executable, str(shim_script), "--repo-root", str(root),
                           "--manifest", str(manifest), "--fail-on-available"]
                    if mb:
                        base_show = subprocess.run(
                            ["git", "show", f"{mb}:TauCeti/mathlib-shims.json"],
                            cwd=root, capture_output=True,
                        )
                        if base_show.returncode == 0:
                            base_m = td_path / "mathlib-shims.json"
                            base_m.write_bytes(base_show.stdout)
                            cmd += ["--base-manifest", str(base_m)]
                            if not any(p in ("lake-manifest.json", "lean-toolchain") for p in diff_names):
                                cmd.append("--only-new")
                    pr = subprocess.run(cmd, cwd=root, env=env, capture_output=True, text=True, timeout=120)
                    if pr.returncode != 0:
                        for line in (pr.stdout + "\n" + pr.stderr).splitlines()[:20]:
                            if line.strip():
                                errs.append(f"[ci/mathlib-shims] {line.strip()}")

    return errs


def run_official_lean_checks(files: list[Path], root: Path) -> list[str]:
    """Run Tau Ceti's official compiled/Lean CI checks scoped to changed modules (fast, ~5s):
    - HeaderStyle.lean (copyright/Authors header audit)
    - ImportHeaders.lean (Lean + Lake dual import header parser: module header, no meta/Lean/Lake/Mathlib.Lean imports)
    - ModuleSystem.lean --modules (compiled .olean has isModule = true)
    - local_axioms.py --modules (propext/Classical.choice/Quot.sound only, no sorryAx/native_decide/custom axioms)
    - lint-dot-notation.py --only-modules (when shared context cache exists)
    """
    import fcntl, json, os, tempfile, time
    errs: list[str] = []
    scripts = _find_tauceti_tools_scripts()
    if scripts is None:
        return errs
    env = _tools_env(scripts)

    rel_paths: list[str] = []
    modules: list[str] = []
    for f in files:
        rel = f.relative_to(root).as_posix() if f.is_relative_to(root) else str(f)
        if rel.startswith("TauCeti/") and rel.endswith(".lean") and (root / rel).is_file():
            rel_paths.append(rel)
            modules.append(rel[:-5].replace("/", "."))
    if not modules:
        return errs

    t0 = time.time()
    with tempfile.NamedTemporaryFile("w", prefix="tauceti-ci-mods-", suffix=".txt", delete=False) as tf:
        tf.write("\n".join(modules) + "\n")
        mod_file = Path(tf.name)

    try:
        slot_fd = _acquire_lean_slot()
        try:
            # 1. Official HeaderStyle.lean
            hs = scripts / "HeaderStyle.lean"
            if hs.is_file():
                pr = subprocess.run(
                    ["lake", "env", "lean", "--run", str(hs), *rel_paths],
                    cwd=root, env=env, capture_output=True, text=True, timeout=60,
                )
                if pr.returncode != 0:
                    for line in (pr.stdout + "\n" + pr.stderr).splitlines():
                        if line.strip() and not line.startswith("header-style:"):
                            errs.append(f"[ci/header-style] {line.strip()}")

            # 2. Official ImportHeaders.lean (scoped to changed files, verifying local imports on disk)
            ih = scripts / "ImportHeaders.lean"
            if ih.is_file():
                payload = [
                    {"file": str((root / rel).resolve()), "components": list(Path(rel[:-5]).parts)}
                    for rel in rel_paths
                ]
                ih_env = {**env, "LEAN_ABORT_ON_PANIC": "1"}
                pr = subprocess.run(
                    ["lake", "env", "lean", "--run", str(ih)],
                    input=json.dumps(payload), cwd=root, env=ih_env, capture_output=True, text=True, timeout=60,
                )
                if pr.returncode == 0 and pr.stdout.strip():
                    try:
                        report = json.loads(pr.stdout)
                        for prob in report.get("problems", []):
                            msg = prob.get("message", "")
                            m_miss = re.search(r"expected (TauCeti/\S+\.lean)", msg)
                            if m_miss and (root / m_miss.group(1)).is_file():
                                continue
                            frel = Path(prob.get("file", "")).relative_to(root).as_posix() if prob.get("file", "").startswith(str(root)) else prob.get("file", "")
                            errs.append(f"{frel}: [ci/import-headers] {msg}")
                    except Exception:
                        pass

            # 3. Official ModuleSystem.lean (--modules scoped)
            ms = scripts / "ModuleSystem.lean"
            if ms.is_file():
                pr = subprocess.run(
                    ["lake", "env", "lean", "--run", str(ms), "--modules", str(mod_file)],
                    cwd=root, env=env, capture_output=True, text=True, timeout=60,
                )
                if pr.returncode != 0:
                    for line in (pr.stdout + "\n" + pr.stderr).splitlines():
                        if line.strip():
                            errs.append(f"[ci/module-system] {line.strip()}")

            # 4. Official local_axioms.py (--modules scoped)
            la = scripts / "local_axioms.py"
            if la.is_file():
                pr = subprocess.run(
                    [sys.executable, str(la), "--modules", str(mod_file), "--root", "TauCeti"],
                    cwd=root, env=env, capture_output=True, text=True, timeout=120,
                )
                if pr.returncode != 0:
                    for line in (pr.stdout + "\n" + pr.stderr).splitlines():
                        if line.strip() and not line.startswith("local-axioms: compiling"):
                            errs.append(f"[ci/axioms] {line.strip()}")

            # 5. Official lint-dot-notation.py (when warm cache exists)
            ldn = scripts / "lint-dot-notation.py"
            dot_cache = Path("/home/box/lean-cache/dot-notation-context.json")
            baseline = root / "scripts/lint-dot-notation-baseline.txt"
            if not baseline.is_file():
                baseline = scripts / "lint-dot-notation-baseline.txt"
            mathlib_root = root / ".lake/packages/mathlib/Mathlib"
            if ldn.is_file() and dot_cache.is_file() and mathlib_root.is_dir():
                pr = subprocess.run(
                    [sys.executable, str(ldn),
                     "--baseline", str(baseline),
                     "--mathlib-root", str(mathlib_root),
                     "--source-root", str(root / "TauCeti"),
                     "--context-cache", str(dot_cache),
                     "--only-modules", str(mod_file)],
                    cwd=root, env=env, capture_output=True, text=True, timeout=60,
                )
                if pr.returncode != 0:
                    for line in (pr.stdout + "\n" + pr.stderr).splitlines():
                        if line.strip():
                            errs.append(f"[ci/dot-notation] {line.strip()}")
        finally:
            fcntl.flock(slot_fd, fcntl.LOCK_UN)
            os.close(slot_fd)
    finally:
        try:
            mod_file.unlink()
        except OSError:
            pass

    dt = time.time() - t0
    status = "OK" if not errs else f"FAIL ({len(errs)})"
    print(f"[official-ci] {status} HeaderStyle+ImportHeaders+ModuleSystem+Axioms on {len(modules)} module(s) ({dt:.1f}s)")
    return errs



def check_wave1_review_classes(
    touched_decls: list[dict],
    all_decls: list[dict],
    changed: list[Path],
    root: Path,
) -> list[str]:
    """Broad class-level hard checks derived from Tau Ceti AI review blocks:
    1. [correctness/unconsumed-prop-def]: new public Prop-valued def/abbrev/structure never used in any theorem/lemma.
    2. [correctness/redundant-measurability-hyp]: theorem taking Measurable/AEStronglyMeasurable on a derived operator
       (maximal function, Poisson integral, convolution, etc.) when integrability/measurability of input is already assumed.
    3. [naming/namespace-api-confusion]: decl inside `namespace Foo` using stem `inverse` when signature uses `Ring.inverse`
       (or similar namespace-stem mismatch with an existing Mathlib `Foo.<stem>`).
    4. [reuse/existing-tauceti-mathlib-api]: re-proving or duplicating located TauCeti/Mathlib APIs
       (IsSolenoidalOn, HasStandardKernel, ContDiffBump.integral_pos, apply_ringInverse_apply, adjugate Piola identity).
    5. [scope/bundled-independent-topics]: adding standalone new files in unrelated subdirectories with no cross-import.
    """
    errs: list[str] = []
    file_texts: dict[str, str] = {}
    for f in changed:
        rel = f.relative_to(root).as_posix()
        file_texts[rel] = f.read_text(encoding="utf-8", errors="replace")

    all_changed_text = "\n".join(file_texts.values())

    # 1. [correctness/unconsumed-prop-def]
    theorem_bodies = []
    for rel, txt in file_texts.items():
        lines = txt.splitlines()
        for d in all_decls:
            if d["file"] == rel and d["kind"] in ("theorem", "lemma", "instance", "example"):
                start = max(0, d["line"] - 1)
                end = min(len(lines), start + max(d.get("body_lines", 0) + 15, 30))
                theorem_bodies.append("\n".join(lines[start:end]))
    thm_corpus = "\n".join(theorem_bodies)

    for d in touched_decls:
        if d["private"] or d["kind"] not in ("def", "abbrev", "structure", "class"):
            continue
        txt = file_texts.get(d["file"], "")
        lines = txt.splitlines()
        start = max(0, d["line"] - 1)
        sig_block = "\n".join(lines[start : min(len(lines), start + 12)])
        is_prop_def = bool(re.search(r":\s*Prop\b", sig_block))
        if not is_prop_def:
            continue
        leaf = d["name"].split(".")[-1]
        if len(leaf) < 4:
            continue
        # Count occurrences in theorem/lemma/instance/example blocks across changed files
        if not re.search(rf"\b{re.escape(leaf)}\b", thm_corpus):
            errs.append(
                f"{d['file']}:{d['line']}: [correctness/unconsumed-prop-def] public Prop definition `{d['name']}` "
                f"has no consuming theorem, lemma, or nontrivial witness in this PR — add a real theorem/witness "
                f"exercising it so correctness can verify it is not vacuous"
            )

    # 1b. [correctness/nonempty-loses-quantitative-params]
    quant_doc_re = re.compile(
        r"(depending only on|uniform in|explicit|quantitative|=\s*1\s*/\s*\d+|\b\d+\s*/\s*\d+\b)"
    )
    for d in touched_decls:
        if d["private"] or d["kind"] not in ("theorem", "lemma"):
            continue
        txt = file_texts.get(d["file"], "")
        lines = txt.splitlines()
        start = max(0, d["line"] - 1)
        sig = " ".join(lines[start : min(len(lines), start + 18)])
        if re.search(r":\s*Nonempty\s*\(", sig) or re.search(r":\s*Nonempty\s+[A-Z]", sig):
            doc_window = "\n".join(lines[max(0, start - 15) : start])
            if quant_doc_re.search(doc_window):
                errs.append(
                    f"{d['file']}:{d['line']}: [correctness/nonempty-loses-quantitative-params] `{d['name']}` "
                    f"returns `Nonempty ...` while its docstring claims explicit/quantitative parameters — return "
                    f"`∃ x : ..., x.field = ...` so the quantitative guarantees live in the Lean type"
                )

    # 2. [correctness/redundant-measurability-hyp]
    derived_op_re = re.compile(
        r"\b(Measurable|AEMeasurable|AEStronglyMeasurable|StronglyMeasurable)\s*"
        r"\([^\n)]{0,120}(maximal|Maximal|poisson|Poisson|convolution|Convolution|hardy|Hardy|carleson|Carleson|tent|Tent)[^\n)]{0,120}\)"
    )
    for d in touched_decls:
        if d["kind"] not in ("theorem", "lemma"):
            continue
        leaf_low = d["name"].split(".")[-1].lower()
        if leaf_low.startswith(("measurable_", "stronglymeasurable_", "aemeasurable_", "aestronglymeasurable_")):
            continue
        txt = file_texts.get(d["file"], "")
        lines = txt.splitlines()
        start = max(0, d["line"] - 1)
        # Read signature up to := or where
        sig_lines = []
        for idx in range(start, min(len(lines), start + 25)):
            sig_lines.append(lines[idx])
            if ":=" in lines[idx]:
                break
        sig = " ".join(sig_lines)
        if derived_op_re.search(sig) and re.search(
            r"\b(Integrable|MemLp|LocallyIntegrable|Continuous|Measurable|AEStronglyMeasurable)\b",
            sig,
        ):
            errs.append(
                f"{d['file']}:{d['line']}: [correctness/redundant-measurability-hyp] `{d['name']}` takes a "
                f"measurability hypothesis on a derived operator (maximal/Poisson/convolution/tent) alongside "
                f"integrability/measurability of the input — prove measurability from the input hypotheses instead "
                f"of weakening the theorem statement"
            )

    # 3. [naming/namespace-api-confusion]
    for d in touched_decls:
        if d["private"]:
            continue
        txt = file_texts.get(d["file"], "")
        lines = txt.splitlines()
        start = max(0, d["line"] - 1)
        # Determine active namespace above line
        ns_stack: list[str] = []
        for ln in lines[:start]:
            s = ln.strip()
            m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.]+)", s)
            if m_ns:
                ns_stack.append(m_ns.group(1))
            elif s.startswith("end "):
                if ns_stack:
                    ns_stack.pop()
        active_ns = ".".join(ns_stack)
        sig = " ".join(lines[start : min(len(lines), start + 20)])
        leaf = d["name"].split(".")[-1]
        if "ContinuousLinearMap" in active_ns and "inverse" in leaf.lower() and "ringinverse" not in leaf.lower():
            if "Ring.inverse" in sig:
                errs.append(
                    f"{d['file']}:{d['line']}: [naming/namespace-api-confusion] `{d['name']}` inside "
                    f"`namespace {active_ns}` uses `inverse` in its name, which denotes `ContinuousLinearMap.inverse`, "
                    f"but the statement is about `Ring.inverse` — rename using `ringInverse` or move namespace"
                )

    # 4. [reuse/existing-tauceti-mathlib-api]
    known_dups = [
        (r"\bIsWeakDivFree\b", "TauCeti's existing `IsSolenoidalOn`"),
        (r"\bIsStandardKernel\b", "TauCeti's existing `HasStandardKernel`"),
    ]
    for rel, txt in file_texts.items():
        for pat, replacement in known_dups:
            if "IsStandardKernel" in pat and "extends IsStandardKernel" in txt:
                continue
            for m in re.finditer(pat, txt):
                line_no = txt[: m.start()].count("\n") + 1
                line_str = txt.splitlines()[line_no - 1]
                if re.search(r"\b(def|abbrev|structure|class)\b", line_str):
                    errs.append(
                        f"{rel}:{line_no}: [reuse/existing-tauceti-mathlib-api] duplicates {replacement} — reuse existing API"
                    )

    # 4b. Additional Mathlib/TauCeti reuse patterns (PR #64174 round-2 findings)
    for rel, txt in file_texts.items():
        if re.search(r"Ring\.mul_inverse_cancel", txt) and re.search(r"comp_apply|mul_def", txt):
            for m in re.finditer(r"Ring\.mul_inverse_cancel", txt):
                ln = txt[: m.start()].count("\n") + 1
                window = "\n".join(txt.splitlines()[max(0, ln - 3) : ln + 3])
                if "comp_apply" in window or "mul_def" in window:
                    errs.append(
                        f"{rel}:{ln}: [reuse/ring-inverse-apply-chain] manual Ring.mul_inverse_cancel + comp_apply/mul_def chain — use `apply_ringInverse_apply`"
                    )
        for m in re.finditer(r"isCompact_singleton[^\n]*compl_mem_cocompact", txt):
            ln = txt[: m.start()].count("\n") + 1
            errs.append(
                f"{rel}:{ln}: [reuse/cobounded-ne-zero] manual isCompact_singleton.compl_mem_cocompact — use `Bornology.eventually_ne_cobounded`"
            )
        for m in re.finditer(r"\b[A-Za-z_][A-Za-z0-9_']*\s+[A-Za-z0-9_']+\s+fun\s+_\s*[↦=>]+\s*1\b", txt):
            ln = txt[: m.start()].count("\n") + 1
            if "FormalMultilinearSeries" in txt:
                errs.append(
                    f"{rel}:{ln}: [reuse/fms-coeff] manual `p k fun _ ↦ 1` on FormalMultilinearSeries — use `FormalMultilinearSeries.coeff` / `apply_eq_pow_smul_coeff`"
                )

    # 4c. [docs/scratch-prose] & [reuse/mathlib-idioms] (PR #64241 findings)
    scratch_re = re.compile(r"(—\s*wait:|--\s*wait:|\bTODO\b|\bFIXME\b|let's check)", re.IGNORECASE)
    for rel, txt in file_texts.items():
        # Scan /-- ... -/ docstrings for scratch/thinking prose
        for dm in re.finditer(r"/--.*?-/ ", txt + " ", re.S):
            doc_body = dm.group(0)
            sm = scratch_re.search(doc_body)
            if sm:
                ln = txt[: dm.start() + sm.start()].count("\n") + 1
                errs.append(
                    f"{rel}:{ln}: [docs/scratch-prose] docstring contains scratch prose `{sm.group(0)}` — rewrite cleanly"
                )
        for m in re.finditer(r"\.decay'\s+0\b", txt):
            ln = txt[: m.start()].count("\n") + 1
            if "SchwartzMap" in txt:
                errs.append(
                    f"{rel}:{ln}: [reuse/mathlib-idioms] manual `.decay' 0` on SchwartzMap — use `SchwartzMap.norm_le_seminorm` / `norm_iteratedFDeriv_le_seminorm`"
                )

    # 5. [scope/bundled-independent-topics]
    new_files = [
        f for f in changed
        if f.relative_to(root).as_posix().startswith("TauCeti/")
        and subprocess.run(
            ["git", "cat-file", "-e", f"origin/main:{f.relative_to(root).as_posix()}"],
            cwd=root, capture_output=True,
        ).returncode != 0
    ]
    if len(new_files) >= 2:
        # Map each new file to its module name and top-3-level directory
        mod_names = {}
        dirs = set()
        for f in new_files:
            rel = f.relative_to(root).as_posix()
            mod = rel[:-5].replace("/", ".")
            mod_names[f] = mod
            parts = Path(rel).parts
            dirs.add("/".join(parts[:-1]))
        if len(dirs) >= 2:
            # Check if every dir is linked by at least one import among new_files
            dir_imports: dict[str, set[str]] = {d: set() for d in dirs}
            for f in new_files:
                rel = f.relative_to(root).as_posix()
                d_src = "/".join(Path(rel).parts[:-1])
                txt = file_texts[rel]
                for g, mod in mod_names.items():
                    if g == f:
                        continue
                    if mod in txt:
                        d_dst = "/".join(Path(g.relative_to(root).as_posix()).parts[:-1])
                        dir_imports[d_src].add(d_dst)
                        dir_imports[d_dst].add(d_src)
            isolated = [d for d, nbrs in dir_imports.items() if not (nbrs - {d})]
            if isolated and len(dirs) >= 2:
                errs.append(
                    f"[scope/bundled-independent-topics] PR adds new files across multiple unrelated directories "
                    f"({sorted(dirs)}) with isolated component(s) {sorted(isolated)} — split independent topics into separate PRs"
                )

    return errs


def main() -> int:
    ap = argparse.ArgumentParser(description="Tau Ceti Pre-PR Quality & Rubric Audit")
    ap.add_argument("--base", default="origin/main", help="Git base ref (default: origin/main)")
    ap.add_argument("--lean", "--typecheck", dest="lean", nargs="*", default=None,
                    help="Also run 'lake build' + Tau Ceti scoped environment linters on changed files")
    ap.add_argument("--pr-body", type=Path, default=None, help="Optional PR body markdown file to validate")
    ap.add_argument("--self-pr", type=int, default=None,
                    help="Number of the PR this branch IS (fix rounds); excluded from no-stack/cross-PR checks")
    args = ap.parse_args()
    global _SELF_PR
    _SELF_PR = args.self_pr

    cwd = Path.cwd()
    root = Path(run_git(["rev-parse", "--show-toplevel"], cwd))
    changed = get_changed_lean_files(args.base, root)
    if not changed:
        print(f"No added/modified .lean files vs {args.base}.")
        return 0

    all_errors: list[str] = []
    all_errors.extend(check_no_stack(changed, root, args.base))
    all_errors.extend(check_fresh_base(root, args.base))
    all_errors.extend(check_namespace_collisions(changed, root))
    all_errors.extend(check_cross_pr_name_collisions(changed, root, args.base))
    all_errors.extend(check_bors_staging(args.self_pr))
    all_errors.extend(run_official_source_checks(changed, root, args.base))
    all_warnings: list[str] = []
    if args.lean is not None:
        lean_targets = [Path(x).resolve() for x in args.lean] or changed
        lean_errs = run_lean_typecheck(lean_targets, root)
        all_errors.extend(lean_errs)
        # Run Tau Ceti's real scoped environment linters on all targets that built cleanly
        failed_rels = {e.split(": [lean]", 1)[0] for e in lean_errs if ": [lean]" in e}
        lint_targets = [
            f for f in lean_targets
            if (f.relative_to(root).as_posix() if f.is_relative_to(root) else str(f)) not in failed_rels
        ]
        if lint_targets:
            all_errors.extend(run_lean_env_lint(lint_targets, root))
            all_errors.extend(run_official_lean_checks(lint_targets, root))
        # Class-level: every lakefile linter / warningAsError diagnostic, recompiled from source.
        all_errors.extend(run_ci_linter_options_check(lean_targets, root))
    all_decls: list[dict] = []
    all_long: list[tuple[str, str, int, int]] = []

    for f in changed:
        rel = f.relative_to(root).as_posix()
        added_lines = get_added_lines(args.base, rel, root)
        is_new_file = subprocess.run(
            ["git", "cat-file", "-e", f"{args.base}:{rel}"],
            cwd=root, capture_output=True,
        ).returncode != 0
        res = check_file(
            f, root,
            added_lines=added_lines if added_lines else None,
            is_new_file=is_new_file,
        )
        all_errors.extend(res["errors"])
        all_warnings.extend(res["warnings"])
        all_decls.extend(res["decls"])
        all_long.extend(res["long_proofs"])

    all_warnings.extend(check_flat_siblings(changed, root))
    all_warnings.extend(check_semantic_patterns(changed, root, args.base))

    touched_decls = [d for d in all_decls if d["is_touched"]]
    all_warnings.extend(check_reuse_duplicates(touched_decls, changed, root))
    all_warnings.extend(check_new_rubric_guards(changed, touched_decls, all_decls, root))
    all_errors.extend(check_manual_stdlib_reimplementation(touched_decls, changed, root))
    all_errors.extend(check_bochner_junk_predicates(touched_decls, changed, root))
    all_errors.extend(check_placement_imported_type_only(changed, all_decls, root, args.base))
    all_errors.extend(check_wave1_review_classes(touched_decls, all_decls, changed, root))
    proof_decls = [d for d in (touched_decls or all_decls) if d["kind"] in ("theorem", "lemma")]
    max_proof_info: tuple[str, int] | None = None
    if proof_decls:
        best = max(proof_decls, key=lambda d: d["body_lines"])
        max_proof_info = (best["name"], best["body_lines"])

    if args.pr_body:
        q3_insts, q3_privs = extract_q3_audit_targets(changed, root, args.base)
        pe, pw = check_pr_body(
            args.pr_body,
            all_long,
            max_proof_info=max_proof_info,
            decl_hyps=extract_theorem_hyps(changed, root),
            q3_required_instances=q3_insts,
            q3_required_privates=q3_privs,
        )
        all_errors.extend(pe)
        all_warnings.extend(pw)

    print(f"=== Tau Ceti Pre-PR Audit ({len(changed)} Lean file(s) changed vs {args.base}) ===")
    print(
        f"Added/modified declarations: {len(touched_decls)} "
        f"({sum(1 for d in touched_decls if not d['private'])} public, "
        f"{sum(1 for d in touched_decls if d['private'])} private) "
        f"[total in touched files: {len(all_decls)}]"
    )
    if max_proof_info:
        print(f"Max proof length (added/modified): {max_proof_info[1]}L ({max_proof_info[0]})")

    for d in touched_decls:
        vis = "private" if d["private"] else "public "
        flag = " [>50L!]" if d["kind"] in ("theorem", "lemma") and d["body_lines"] > 50 else ""
        print(f"  {vis} {d['kind']:<9} {d['name']:<48} ({d['body_lines']:>3}L)  {d['file']}:{d['line']}{flag}")

    if all_warnings:
        print(f"\n--- WARNINGS ({len(all_warnings)}) ---")
        for w in all_warnings:
            print(f"  [WARN] {w}")

    if all_errors:
        print(f"\n--- HARD ERRORS ({len(all_errors)}) ---")
        for e in all_errors:
            print(f"  [FAIL] {e}")
        return 1

    print("\nPASS: 0 hard errors. Proceed to 11-rubric self-audit & module-only lean-check + lint.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
