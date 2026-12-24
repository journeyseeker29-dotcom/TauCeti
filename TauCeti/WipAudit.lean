import Lean
import TauCeti.Combinatorics.DecisionTree.Degree.Sensitivity
import TauCeti.Algebra.MvPolynomial.BooleanCube
import TauCeti.Combinatorics.DecisionTree.Sensitivity

/-! Finds hypotheses that are stronger than statement and proof use. Not a `module` file on purpose:
only then the proofs of the imported modules are visible. Each printed line is a candidate. -/

set_option warningAsError false
set_option linter.mathlibStandardSet false
open Lean Meta Std

namespace WipAudit

/-- Binder `x` is used at class/structure `cls`, as argument number `via.2` of the constant `via.1`. -/
structure Use (α : Type) where
  x : α
  cls : Name
  via : Option (Name × Nat)
  deriving BEq, Hashable

/-- `edges`: forgetful instances `C.toD` and `[C] : D` with `D` a proposition, with the position of `C`. -/
structure Ctx where
  edges : HashMap Name (Name × Nat)
  adj : HashMap Name (Array (Name × Name))

def peel : Expr → Array (BinderInfo × Expr) → Array (BinderInfo × Expr) × Expr
  | .forallE _ d b bi, a => peel b (a.push (bi, d))
  | .mdata _ e, a => peel e a
  | e, a => (a, e)

def last : Name → String | .str _ s => s | _ => ""
def isPropCls (env : Environment) (n : Name) : Bool :=
  (env.find? n).any fun i => (peel i.type #[]).2 == .sort .zero
def value? : ConstantInfo → Option Expr
  | .thmInfo t => some t.value | .defnInfo d => some d.value | _ => none

def mkCtx : MetaM Ctx := do
  let env ← getEnv
  let insts := (instanceExtension.getState (genRecorded := true) env).instanceNames
  let all := env.constants.fold (init := #[]) fun a c i => if insts.contains c then a.push (c, i) else a
  let mut ctx : Ctx := ⟨{}, {}⟩
  for (c, i) in all do
    let (bs, r) := peel i.type #[]
    let some D := r.getAppFn.constName? | continue
    let some (bi, d) := bs.back? | continue
    let some C := d.getAppFn.constName? | continue
    unless bi == .instImplicit && isClass env D && isClass env C && C != D do continue
    if (c.getPrefix == C && last c == "to" ++ last D) || c == `instDistribLatticeOfLinearOrder || (isPropCls env D
        && bs.all (·.1 != .default) && (bs.filter (·.1 == .instImplicit)).size == 1) then
      ctx := ⟨ctx.edges.insert c (D, bs.size - 1), ctx.adj.insert C ((ctx.adj.getD C #[]).push (c, D))⟩
  return ctx

/-- All classes that `C` provides, each with the path of instances that leads to it. -/
def Ctx.closure (ctx : Ctx) (C : Name) : HashMap Name (List Name) := Id.run do
  let mut seen : HashMap Name (List Name) := {(C, [])}
  let mut todo := #[C]
  let mut k := 0
  while k < todo.size do
    let A := todo[k]!; k := k + 1
    for (c, D) in ctx.adj.getD A #[] do
      unless seen.contains D do seen := seen.insert D (seen[A]! ++ [c]); todo := todo.push D
  return seen

/-- `e` is a tracked variable below forgetful instances: the variable, its class there, other arguments. -/
partial def chain (ctx : Ctx) (cls : HashMap FVarId Name) (e : Expr) : Option (FVarId × Name × Array Expr) :=
  match e.getAppFn with
  | .fvar x => cls[x]?.map (x, ·, e.getAppArgs)
  | .const c _ => do
    let (D, j) ← ctx.edges[c]?
    guard (e.getAppNumArgs == j + 1)
    let (x, _, ps) ← chain ctx cls e.appArg!
    return (x, D, ps ++ e.getAppArgs.pop)
  | .mdata _ b => if e.isMData then chain ctx cls b else none
  | _ => none

/-- Unfolds auxiliary constants (`foo._proof_1`, `foo._simp_1`, matchers) that take a tracked variable. -/
def unfoldAux? (env : Environment) (ctx : Ctx) (cls : HashMap FVarId Name) (e : Expr) : Option Expr := do
  let .const c us := e.getAppFn | none
  guard ((privateToUserName c).isInternalDetail && e.getAppArgs.any (chain ctx cls · |>.isSome))
  let i ← env.find? c
  return ((← value? i).instantiateLevelParams i.levelParams us).beta e.getAppArgs

structure S where
  visited : HashSet Expr := {}
  seen : HashSet FVarId := {}
  uses : HashSet (Use FVarId) := {}

partial def visit (ctx : Ctx) (cls : HashMap FVarId Name) (e : Expr) : StateT S MetaM Unit := do
  if !e.hasFVar || (← get).visited.contains e then return
  modify fun s => { s with visited := s.visited.insert e }
  let mark (e : Expr) (via : Option (Name × Nat)) : StateT S MetaM Unit := do
    match chain ctx cls e with
    | some (x, D, ps) =>
      modify fun s => { s with seen := s.seen.insert x, uses := s.uses.insert ⟨x, D, via⟩ }
      ps.forM (visit ctx cls)
    | none => visit ctx cls e
  if (chain ctx cls e).isSome then mark e none
  else if let some e' := unfoldAux? (← getEnv) ctx cls e then visit ctx cls e'
  else match e with
  | .fvar x => modify fun s => { s with seen := s.seen.insert x }
  | .app .. =>
    let f := e.getAppFn
    visit ctx cls f
    for a in e.getAppArgs, i in [0:e.getAppNumArgs] do mark a (f.constName?.map (·, i))
  | .lam _ d b _ | .forallE _ d b _ => visit ctx cls d; visit ctx cls b
  | .letE _ t v b _ => visit ctx cls t; visit ctx cls v; visit ctx cls b
  | .mdata _ b => visit ctx cls b
  | .proj T i b => mark b (some (T ++ (getStructureFields (← getEnv) T)[i]!, 0))
  | _ => pure ()

structure Binder where
  name : Name
  bi : BinderInfo
  cls : Option Name
  type : String
  seen : Bool

/-- Binders of `c`, their uses in the rest of the statement and in the value, and the value's head. -/
def usage (ctx : Ctx) (c : Name) (pp : Bool) : MetaM (Array Binder × Array (Use Nat) × Expr) := do
  let info ← getConstInfo c
  let some v := value? info | return (#[], #[], default)
  let env ← getEnv
  forallTelescope info.type fun xs concl => do
    let mut cls : HashMap FVarId Name := {}
    for x in xs do
      let d ← x.fvarId!.getDecl
      if let some T := (peel d.type #[]).2.getAppFn.constName? then
        if isClass env T || (isStructure env T && !d.type.isForall) then cls := cls.insert x.fvarId! T
    let ds ← xs.mapM (·.fvarId!.getDecl)
    let body := v.beta xs
    let walk : StateT S MetaM Unit := do
      for d in ds do visit ctx cls d.type
      visit ctx cls concl
      visit ctx cls body
    let (_, s) ← walk.run {}
    let bs ← ds.mapM fun d => do
      let ty ← if pp then toString <$> ppExpr d.type else pure ""
      return Binder.mk d.userName d.binderInfo cls[d.fvarId]? ty (s.seen.contains d.fvarId)
    let us := s.uses.toArray.filterMap fun u => (xs.idxOf? (.fvar u.x)).map (⟨·, u.cls, u.via⟩)
    return (bs, us, body.consumeMData.getAppFn)

/-- Weaker classes that provide everything in `R`, if they do not share data; `none` if `C` is needed. -/
def weaker (env : Environment) (ctx : Ctx) (C : Name) (R : Array Name) : Option (Array Name) := do
  let up := (ctx.closure C).fold (init := #[]) fun a D _ => if D == C then a else a.push (D, ctx.closure D)
  let cl (D : Name) := ctx.closure D
  let mut R := R
  for _ in [0:R.size + 1] do
    guard (!R.contains C && !R.isEmpty)
    R := R.filter fun D => !R.any fun E => E != D && (cl E).contains D
    let clash := R.findSome? fun a => (R.find? fun b => a != b &&
      (cl a).any fun D _ => (cl b).contains D && !isPropCls env D).map (a, ·)
    let some (a, b) := clash | break
    let ok := up.filter fun (_, k) => k.contains a && k.contains b && !k.contains C
    let (A, _) ← ok.foldl (init := none) fun m p =>
      if m.all fun (q : Name × HashMap Name (List Name)) => p.2.size < q.2.size then some p else m
    R := (R.filter fun D => D != a && D != b).push A
  guard (0 < R.size && R.size ≤ 3)
  return R.filter (!isPropCls env ·) ++ R.filter (isPropCls env ·)

/-- Do statement and proof of `c` still typecheck with binder `i` replaced by the classes `As`? -/
partial def recheck (ctx : Ctx) (c : Name) (i : Nat) (C : Name) (As : Array Name) : MetaM String := do
  let info ← getConstInfo c
  forallBoundedTelescope info.type (some (i + 1)) fun ys rest => do
    let x := ys[i]!
    let cls : HashMap FVarId Name := {(x.fvarId!, C)}
    let rec repl (fuel : Nat) (e : Expr) : MetaM Expr := transform e (pre := fun e => do
      match fuel, chain ctx cls e with
      | k + 1, some (_, D, _) =>
        if D == C then throwError "used whole"
        let some r ← synthInstance? (← repl k (← inferType e)) | throwError "no instance"
        return .done r
      | _, _ => return match unfoldAux? (← getEnv) ctx cls e with | some e' => .visit e' | none => .continue)
    let decls := As.map fun A => (`inst, BinderInfo.instImplicit, fun (_ : Array Expr) => do
      let mut e := x
      for k in (ctx.closure C)[A]! do e ← mkAppOptM k (Array.replicate ctx.edges[k]!.2 none |>.push (some e))
      repl 5 (← instantiateMVars (← inferType e)))
    let tryIt (m : MetaM Unit) : MetaM String :=
      tryCatchRuntimeEx (withCurrHeartbeats do m; return "pass") fun _ => return "fail"
    withLCtx (← getLCtx) ((← getLocalInstances).filter (·.fvar != x)) do
    tryCatchRuntimeEx (withLocalDecls decls fun _ => do
      let st ← tryIt do check (← repl 5 rest)
      let pr ← tryIt do
        let v ← repl 5 ((value? info).get!.beta ys)
        check v; unless ← isDefEq (← inferType v) (← repl 5 rest) do throwError "type"
      return s!"statement {st}, proof {pr}") fun _ => return "not rechecked"

/-- Does binder `j` of `c` (a linear order) serve only as a preorder with `le_total`? Looks into lemmas. -/
partial def onlyTotal (ctx : Ctx) (memo : IO.Ref (HashMap (Name × Nat) Bool)) (c : Name) (j : Nat) : MetaM Bool := do
  if let some b := (← memo.get)[(c, j)]? then return b
  if (← memo.get).size > 400 then return false
  let env ← getEnv
  let pre := ctx.closure ``Preorder
  let (_, us, _) ← usage ctx c false
  let isThm := (env.find? c).any (· matches .thmInfo _)
  let mut ok := !us.isEmpty
  for u in us do
    if ok && u.x == j && !pre.contains u.cls && u.cls != ``Std.Total then
      ok ← match u.via with
        | some (k, m) =>
          if k == `LinearOrder.le_total then pure true
          else if env.isProjectionFn k then pure (isThm && (last k).startsWith "toDecidable")
          else onlyTotal ctx memo k m
        | none => pure false
  memo.modify (·.insert (c, j) ok)
  return ok

/-- The part of `h : T` that argument `m` of `k` uses: a projection, or a lemma `T.foo` about `h` alone. -/
def part? (env : Environment) (T : Name) : Option (Name × Nat) → Option String
  | some (k, m) => do
    guard (k.getPrefix == T)
    let isParent := (getStructureParentInfo env T).any (·.projFn == k)
    if isParent || (getStructureFields env T).contains (.mkSimple (last k)) then return last k
    let .thmInfo t ← env.find? k | none
    let bs := (peel t.type #[]).1
    guard ((List.range m).all fun a => bs[a]!.1 == .instImplicit || bs[m]!.2.hasLooseBVar (m - 1 - a))
    return last k
  | none => none

def audit (ctx : Ctx) (memo : IO.Ref (HashMap (Name × Nat) Bool)) (c : Name) : MetaM Unit := do
  let env ← getEnv
  let (bs, us, head) ← usage ctx c true
  let say (s : String) := logInfo s!"AUDIT {privateToUserName c}: {s}"
  for b in bs, i in [0:bs.size] do
    let mine := us.filter (·.x == i)
    if !b.seen then
      if b.bi == .instImplicit then say s!"[{b.type}] is not used"
      else if b.bi == .default && !(last b.name).startsWith "_" then say s!"({b.name} : {b.type}) is not used"
    else if let some C := b.cls then
      if b.bi == .instImplicit then
        if let some As := weaker env ctx C (mine.map (·.cls)).toList.eraseDups.toArray then
          let r ← recheck ctx c i C As
          unless r.startsWith "statement fail" do
            say s!"[{b.type}]: only {", ".intercalate (As.map toString).toList} is used ({r})"
        else if C == `LinearOrder then
          if ← onlyTotal ctx memo c i then
            say s!"[{b.type}]: only Preorder and le_total are used, also inside the lemmas applied"
      else if b.bi == .default && !([``Fin, ``Subtype, ``Prod, ``Sigma, ``PSigma].contains C) then
        let ps := (mine.map fun u => part? env C u.via).toList.eraseDups
        let restates := head.constName?.any fun k => last k == last c || (part? env C (some (k, 0))).isSome
        unless restates || env.getModuleIdxFor? C == env.getModuleIdxFor? c || ps.contains none || ps.length > 2 || (getStructureFields env C).size ≤ ps.length do
          say s!"{b.name} : {b.type} used only via {", ".intercalate (ps.filterMap id)}"

def run (mods : List Name) : MetaM Unit := do
  let t0 ← IO.monoMsNow
  let env ← getEnv
  let ctx ← mkCtx
  let memo ← IO.mkRef {}
  let ids := mods.filterMap env.getModuleIdx?
  unless ids.length == mods.length do throwError "AUDIT: a module is not imported"
  let cs := env.constants.fold (init := #[]) fun a c _ => if (env.getModuleIdxFor? c).any ids.contains then a.push c else a
  let t1 ← IO.monoMsNow
  let mut n := 0
  for c in cs.qsort Name.lt do
    let u := privateToUserName c
    if u.isInternalDetail || env.isProjectionFn c || ctx.edges.contains c || (← isAutoDeclOrPrivate_Internal u)
      || ((env.find? c).bind value?).isNone || (← findDeclarationRanges? c).isNone then continue
    n := n + 1
    tryCatchRuntimeEx (withCurrHeartbeats (audit ctx memo c)) fun e => logInfo m!"AUDIT {u}: skipped, {e.toMessageData}"
  logInfo s!"AUDIT done: {n} declarations, {ctx.edges.size} forgetful instances, setup {t1 - t0} ms, audit {(← IO.monoMsNow) - t1} ms"

end WipAudit

set_option maxHeartbeats 1000000 in
run_meta WipAudit.run [
  `TauCeti.Combinatorics.DecisionTree.Degree.Sensitivity, `TauCeti.Algebra.MvPolynomial.BooleanCube, `TauCeti.Combinatorics.DecisionTree.Sensitivity
  ]

open MvPolynomial
#check @TauCeti.exactDegree_le_sensitivity_sq
#check @MvPolynomial.coeff_indicator_eq_sum_powerset_eval
#check @TauCeti.sensitivityAt_extend_le
#check @TauCeti.sensitivity_extend_le
#print axioms TauCeti.exactDegree_le_sensitivity_sq
#print axioms MvPolynomial.coeff_indicator_eq_sum_powerset_eval
#print axioms TauCeti.sensitivity_extend_le

/-- the next step of section 5.3 -/
example {n : ℕ} (f : (Fin n → Bool) → Bool) :
    TauCeti.exactDegree f ≤ TauCeti.blockSensitivity f ^ 2 :=
  (TauCeti.exactDegree_le_sensitivity_sq f).trans
    (Nat.pow_le_pow_left (TauCeti.sensitivity_le_blockSensitivity f) 2)

/-- a restricted function has degree at most the square of the sensitivity of the whole function -/
example {m n : ℕ} (f : (Fin n → Bool) → Bool) (e : Fin m ↪ Fin n) (a : Fin n → Bool) :
    TauCeti.exactDegree (fun y => f (Function.extend e y a)) ≤ TauCeti.sensitivity f ^ 2 :=
  (TauCeti.exactDegree_le_sensitivity_sq _).trans
    (Nat.pow_le_pow_left TauCeti.sensitivity_extend_le 2)

/-- `S = ∅`: the constant coefficient -/
example {R ι : Type*} [CommRing R] {p : MvPolynomial ι R} (hp : p ∈ restrictDegree ι R 1) :
    p.coeff 0 = eval 0 p := by
  simpa [show Finsupp.indicator (∅ : Finset ι) (fun _ _ ↦ 1) = (0 : ι →₀ ℕ) by
    ext; simp [Finsupp.indicator_apply]] using
    coeff_indicator_eq_sum_powerset_eval hp ∅
