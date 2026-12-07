import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelPass.Defs
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.AdderCorrect
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionPowerSched

/-! # Tests selection, pass block: unary depth

A structural depth tactic (adapted from the Factors layer's `factor_depth`) reduces the depth of the
pass block to the leaf depth lemmas and the two line-gadget depth hypotheses. -/

namespace RelativizedClasses

open Complexity

/-- An input register source has constant depth with a unary representation. -/
theorem passBitSourceDepth_unary {w : List Bool → ℕ} : UnaryFn (fun x => (bitSource (w x)).depth) :=
  UnaryFn.const 0

/-- Replicating a schedule in parallel preserves its unary depth bound. -/
theorem passReplicateDepth_unary {s : List Bool → LayerSchedule} {n : List Bool → ℕ}
    (h : UnaryFn (fun x => (s x).depth)) : UnaryFn (fun x => ((s x).replicate (n x)).depth) := h

/-- A unary word exponent gives a unary depth for the carry adder. -/
theorem passCarryAdderDepth_unary {q : List Bool → ℕ} (hq : UnaryFn q) :
    UnaryFn (fun x => (carryAdderSchedule (q x)).depth) :=
  (((UnaryFn.const 2).mul hq).add (UnaryFn.const 8)).of_eq fun x => (carryAdder_depth (q x)).symm

/-- Each fixed Gaussian fraction operation has unary depth in the word exponent. -/
theorem passGaussianFractionDepth_unary {q : List Bool → ℕ} (hq : UnaryFn q)
    (op : GaussianFractionOperation) :
    UnaryFn (fun x => (gaussianFractionSchedule (q x) op).depth) := by
  let S := fun x => gaussianFractionSource (q x)
  let route := fun x => wordProductFactorRoute (q x)
    (fun row term factor => fractionOperandGate (q x) (op.factor row term factor))
  have hS : UnaryFn (fun x => (S x).depth) := UnaryFn.const 0
  exact (wordProductSumsDepth_unary hq hS route).add ((UnaryFn.const 1).add (UnaryFn.const 0))

/-- Unary word and exponent-bit dimensions suffice for the power schedule depth. -/
theorem passGaussianFractionPowerDepth_unary {q t : List Bool → ℕ} (hq : UnaryFn q) (ht : UnaryFn t)
    (exponent : List Bool → ℕ) : UnaryFn
      (fun x => (gaussianFractionPowerSchedule (q x) (t x) (exponent x)).depth) := by
  let c := UnaryFn.const
  exact (c 0).add ((c 1).add ((c 0).add (ht.mul ((passGaussianFractionDepth_unary hq .mul).add
    (c 1)))))

open Lean Meta Elab Tactic in
/-- Depth lemmas indexed by the head constant of the schedule. -/
def passDepthTable : List (Name × Name) :=
  [(``LayerSchedule.routeInto, ``routeIntoDepth_unary),
   (``LayerSchedule.parallelPair, ``parallelPairDepth_unary),
   (``broadcastFamily, ``broadcastFamilyDepth_unary),
   (``bitSource, ``passBitSourceDepth_unary),
   (``LayerSchedule.replicate, ``passReplicateDepth_unary),
   (``wordSumSchedule, ``wordSumDepth_unary),
   (``wordProductBank, ``wordProductBankDepth_unary),
   (``productSchedule, ``productDepth_unary),
   (``carryAdderSchedule, ``passCarryAdderDepth_unary),
   (``parallelDivisionSchedule, ``parallelDivisionDepth_unary),
   (``gaussianFractionSchedule, ``passGaussianFractionDepth_unary),
   (``gaussianFractionPowerSchedule, ``passGaussianFractionPowerDepth_unary),
   (``weightedPowerSchedule, ``weightedPowerDepth_unary),
   (``gaussianSumFromRecords, ``gaussianSumFromRecordsDepth_unary),
   (``wordProductSums, ``wordProductSumsDepth_unary),
   (``binaryTreeSchedule, ``binaryTreeScheduleDepth_unary)]

open Lean Meta Elab Tactic in
/-- One structural step on a goal `UnaryFn (fun x => e)`: split arithmetic, apply the lemma of the
head combinator of a depth, or unfold the head of the schedule once. -/
def passDepthStep (g : MVarId) : MetaM (Option (List MVarId)) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``Complexity.UnaryFn 1 do return none
  let f := t.appArg!
  unless f.isLambda do return none
  lambdaTelescope f fun xs body => do
    let body := body.consumeMData.headBeta
    let rebuild (b : Expr) : MetaM (Option (List MVarId)) := do
      let newF ← mkLambdaFVars xs b
      let g' ← g.replaceTargetDefEq (mkApp (mkConst ``Complexity.UnaryFn) newF)
      return some [g']
    let applyLemma (lem : Name) : MetaM (Option (List MVarId)) := do
      let e ← mkConstWithFreshMVarLevels lem
      try
        let gs ← g.apply e
        return some gs
      catch _ => return none
    if !xs.any (fun x => body.containsFVar x.fvarId!) then
      return ← applyLemma ``Complexity.UnaryFn.const
    if body.isAppOfArity ``HAdd.hAdd 6 then return ← applyLemma ``Complexity.UnaryFn.add
    if body.isAppOfArity ``HMul.hMul 6 then return ← applyLemma ``Complexity.UnaryFn.mul
    if body.isAppOfArity ``HSub.hSub 6 then return ← applyLemma ``Complexity.UnaryFn.sub
    if body.isAppOfArity ``HDiv.hDiv 6 then return ← applyLemma ``Complexity.UnaryFn.div
    if body.isAppOfArity ``Max.max 4 then return ← applyLemma ``Complexity.UnaryFn.max
    let E? : Option Expr :=
      if body.isAppOfArity ``LayerSchedule.depth 1 then some body.appArg!
      else match body with
        | .proj ``LayerSchedule 1 e => some e
        | _ => none
    let some E := E? | return none
    let E := E.consumeMData.headBeta
    let rebuildE (E' : Expr) := rebuild (mkApp (mkConst ``LayerSchedule.depth) E')
    if let .letE _ _ v b _ := E then
      return ← rebuildE (b.instantiate1 v)
    if E.isAppOfArity ``LayerSchedule.mk 7 then
      return ← rebuild (E.getArg! 1)
    match E.getAppFn with
    | .const c _ =>
      match passDepthTable.lookup c with
      | some lem => applyLemma lem
      | none =>
        match ← unfoldDefinition? E with
        | some E' => rebuildE E'.headBeta
        | none =>
          let E' ← whnfD E
          if E' == E then return none else rebuildE E'
    | _ =>
      let E' ← whnfD E
      if E' == E then return none else rebuildE E'

open Lean Meta Elab Tactic in
/-- Close a goal by a hypothesis of syntactically the same type. -/
def passDepthHyp (g : MVarId) : MetaM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  for ld in (← getLCtx) do
    if ld.isImplementationDetail then continue
    let ty ← instantiateMVars ld.type
    if ty == t then
      g.assign ld.toExpr
      return true
  return false

open Lean Meta Elab Tactic in
/-- Run the structural steps to a fixed point; side goals are tried by `assumption`. -/
partial def passDepthLoop (fuel : ℕ) (work : List MVarId) (left : Array MVarId) :
    MetaM (Array MVarId) := do
  match fuel, work with
  | 0, _ => return left ++ work.toArray
  | _, [] => return left
  | fuel + 1, g :: rest =>
    if ← g.isAssigned then return ← passDepthLoop fuel rest left
    if ← passDepthHyp g then return ← passDepthLoop fuel rest left
    match ← passDepthStep g with
    | some gs => passDepthLoop fuel (gs ++ rest) left
    | none =>
      if ← (try g.assumptionCore catch _ => pure false) then passDepthLoop fuel rest left
      else passDepthLoop fuel rest (left.push g)

open Lean Meta Elab Tactic in
/-- Structural unary-depth tactic for layer schedules. -/
elab (name := passDepthTactic) "pass_depth" : tactic => do
  let gs ← getGoals
  let left ← passDepthLoop 100000 gs #[]
  let left ← left.filterM fun g => do return !(← g.isAssigned)
  setGoals left.toList

section Block

variable {avoid variation : ℕ → ℕ → LayerSchedule} {q d r c : List Bool → ℕ}

/-- The modular subtraction used in the pass block has unary depth. -/
theorem passSubDepth_unary (hq : UnaryFn q) : UnaryFn (fun x => (passSub (q x)).depth) := by
  pass_depth

/-- The vertex computation at a fixed orientation has unary depth. -/
theorem passVertDepth_unary (hq : UnaryFn q) (right upper : Bool) :
    UnaryFn (fun x => (fractionSplitVertexSchedule (q x) right upper).depth) := by
  cases right <;> cases upper <;> pass_depth

/-- The contour radius schedule has unary depth independently of the other binary parameters. -/
theorem passRadDepth_unary (hq : UnaryFn q) :
    UnaryFn (fun x => (passRad (q x) (d x) (r x) (c x)).depth) := by
  pass_depth

/-- The shift and radius stages together have unary depth in the word exponent. -/
theorem passS2Depth_unary (hq : UnaryFn q) :
    UnaryFn (fun x => (passS2 (q x) (d x) (r x) (c x)).depth) := by
  have h1 : UnaryFn (fun x => (passS1 (q x) (r x) (c x)).depth) := by
    unfold passS1
    exact regStageDepth_unary (UnaryFn.const 0) (passReplicateDepth_unary (passSubDepth_unary hq))
      _ _ _ _
  unfold passS2
  exact regStageDepth_unary h1 (passRadDepth_unary hq) _ _ _ _

/-- A fixed number of vertex orientations preserves unary depth. -/
theorem passSVDepth_unary (hq : UnaryFn q) (o : ℕ) :
    UnaryFn (fun x => (passSV (q x) (d x) (r x) (c x) o).depth) := by
  induction o with
  | zero => exact passS2Depth_unary hq
  | succ o ih =>
    show UnaryFn (fun x => (regStage (passSV (q x) (d x) (r x) (c x) o)
      (passB3 (q x) + o * (3 * (3 * 2 ^ q x))) ((passVert (q x) o).replicate 3)
      (bankRoute (passVert (q x) o) (passVertexGate (q x) (d x) (c x)))
      (passB3 (q x) + (o + 1) * (3 * (3 * 2 ^ q x)))
      (bankGather (passVert (q x) o).width (3 * 2 ^ q x))).depth)
    have hv : UnaryFn (fun x => (passVert (q x) o).depth) :=
      passVertDepth_unary hq (decide (2 ≤ o)) (decide (o % 2 = 1))
    exact regStageDepth_unary ih (passReplicateDepth_unary hv) _ _ _ _

/-- The full pass circuit has unary depth when the segment and contour schedules do. -/
theorem passBlockDepth_unary (hq : UnaryFn q)
    (hA : UnaryFn (fun x => (avoid (q x) (d x)).depth))
    (hV : UnaryFn (fun x => (variation (q x) (d x)).depth)) :
    UnaryFn (fun x => (passBlock avoid variation (q x) (d x) (r x) (c x)).depth) := by
  have hS := passSubDepth_unary hq
  have h6 := passSVDepth_unary (d := d) (r := r) (c := c) hq 4
  have h7 : UnaryFn (fun x => (passS7 avoid (q x) (d x) (r x) (c x)).depth) := by
    unfold passS7
    exact regStageDepth_unary h6 (passReplicateDepth_unary hA) _ _ _ _
  have h8 : UnaryFn (fun x => (passS8 avoid variation (q x) (d x) (r x) (c x)).depth) := by
    unfold passS8
    exact regStageDepth_unary h7 (passReplicateDepth_unary hV) _ _ _ _
  have h9 : UnaryFn (fun x => (passS9 avoid variation (q x) (d x) (r x) (c x)).depth) := by
    unfold passS9
    exact regStageDepth_unary h8 (passReplicateDepth_unary hS) _ _ _ _
  have h10 : UnaryFn (fun x => (passS10 avoid variation (q x) (d x) (r x) (c x)).depth) := by
    unfold passS10
    exact regStageDepth_unary h9 (passReplicateDepth_unary hS) _ _ _ _
  have h11 : UnaryFn (fun x => (passS11 avoid variation (q x) (d x) (r x) (c x)).depth) := by
    unfold passS11
    exact regStageDepth_unary h10 (passReplicateDepth_unary hS) _ _ _ _
  have h12 : UnaryFn (fun x => (passS12 avoid variation (q x) (d x) (r x) (c x)).depth) := by
    unfold passS12
    exact regStageDepth_unary h11 (hq) _ _ _ _
  have h13 : UnaryFn (fun x => (passS13 avoid variation (q x) (d x) (r x) (c x)).depth) := by
    unfold passS13
    exact regStageDepth_unary h12 (UnaryFn.const 0) _ _ _ _
  have h14 : UnaryFn (fun x => (passS14 avoid variation (q x) (d x) (r x) (c x)).depth) := by
    unfold passS14
    exact regStageDepth_unary h13 (UnaryFn.const 0) _ _ _ _
  have h15 : UnaryFn (fun x => (passS15 avoid variation (q x) (d x) (r x) (c x)).depth) := by
    unfold passS15
    exact regStageDepth_unary h14 (UnaryFn.const 0) _ _ _ _
  have h16 : UnaryFn (fun x => (passS16 avoid variation (q x) (d x) (r x) (c x)).depth) := by
    unfold passS16
    exact regStageDepth_unary h15 (passReplicateDepth_unary hS) _ _ _ _
  have h17 : UnaryFn (fun x => (passS17 avoid variation (q x) (d x) (r x) (c x)).depth) := by
    unfold passS17
    exact regStageDepth_unary h16 (passReplicateDepth_unary hq) _ _ _ _
  have h18 : UnaryFn (fun x => (passS18 avoid variation (q x) (d x) (r x) (c x)).depth) := by
    unfold passS18
    exact regStageDepth_unary h17 (UnaryFn.const 0) _ _ _ _
  have h19 : UnaryFn (fun x => (passS19 avoid variation (q x) (d x) (r x) (c x)).depth) := by
    unfold passS19
    exact regStageDepth_unary h18 (UnaryFn.const 4) _ _ _ _
  unfold passBlock
  exact routeIntoDepth_unary h19 (UnaryFn.const 0) _

end Block

end RelativizedClasses
