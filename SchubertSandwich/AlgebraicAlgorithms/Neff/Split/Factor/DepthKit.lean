import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Factor.Schedule
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Bounds.ComposedDepth
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.AdderCorrect
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionPowerSched

/-! # Leaf depth lemmas and a structural depth tactic for the Factors schedule

The contour leaf lemmas are stated under `factor`-prefixed names. -/

namespace RelativizedClasses

open Complexity

/-- The factor stage's input source has unary depth. -/
theorem factorBitSourceDepth_unary {w : List Bool → ℕ} : UnaryFn (fun x => (bitSource
    (w x)).depth) :=
  UnaryFn.const 0

/-- Replicating the same layer schedule preserves its unary-computable depth. -/
theorem factorReplicateDepth_unary {s : List Bool → LayerSchedule} {n : List Bool → ℕ}
    (h : UnaryFn (fun x => (s x).depth)) : UnaryFn (fun x => ((s x).replicate (n x)).depth) := h

/-- The factor stage's carry adder has unary-computable depth in the word exponent. -/
theorem factorCarryAdderDepth_unary {q : List Bool → ℕ} (hq : UnaryFn q) :
    UnaryFn (fun x => (carryAdderSchedule (q x)).depth) :=
  (((UnaryFn.const 2).mul hq).add (UnaryFn.const 8)).of_eq fun x => (carryAdder_depth (q x)).symm

/-- The modular powering schedule has unary-computable depth from the word exponent. -/
theorem factorModularPowerDepth_unary {q : List Bool → ℕ} (hq : UnaryFn q)
    (exponent : List Bool → ℕ) : UnaryFn (fun x => (powerSchedule (q x) (exponent x)
      (q x)).depth) := by
  let c := UnaryFn.const
  exact ((c 1).add (hq.mul ((c 2).add (hq.mul (((c 2).mul hq).add (c 9)))))).of_eq
    fun x => (powerSchedule_depth (q x) (exponent x) (q x)).symm

/-- Weighted rational powering has unary-computable depth from the word exponent. -/
theorem factorWeightedRationalPowerDepth_unary {q : List Bool → ℕ} (hq : UnaryFn q) (degree
    : List Bool → ℕ) :
    UnaryFn (fun x => (weightedRationalPower (q x) (degree x)).depth) := by
  let c := UnaryFn.const
  let hN := (c 0).add ((c 1).add (weightedPowerDepth_unary hq degree))
  let hD := (((c 0).add ((c 1).add (factorModularPowerDepth_unary hq degree))).add
    ((c 1).add (productDepth_unary hq)))
  exact (hN.add ((c 1).add hD)).add ((c 1).add (c 0))

/-- The Taylor shift circuit has unary-computable depth from the word exponent. -/
theorem factorTaylorShiftDepth_unary {q : List Bool → ℕ} (hq : UnaryFn q) (degree : List Bool → ℕ) :
    UnaryFn (fun x => (taylorShiftSchedule (q x) (degree x)).depth) :=
  (UnaryFn.const 0).add ((UnaryFn.const 1).add (factorWeightedRationalPowerDepth_unary hq degree))

/-- The homogeneous composition circuit has unary-computable depth from the word exponent. -/
theorem factorHomogeneousComposeDepth_unary {q : List Bool → ℕ} (hq : UnaryFn q) (degree
    : List Bool → ℕ) :
    UnaryFn (fun x => (homogeneousComposeSchedule (q x) (degree x)).depth) :=
  (UnaryFn.const 0).add ((UnaryFn.const 1).add (factorWeightedRationalPowerDepth_unary hq degree))

/-- The Gaussian geometric power circuit has unary-computable depth from the word exponent. -/
theorem factorGaussianGeometricPowerDepth_unary {q : List Bool → ℕ} (hq : UnaryFn q)
    (degree : List Bool → ℕ) :
    UnaryFn (fun x => (gaussianGeometricPowerSchedule (q x) (degree x)).depth) :=
  (UnaryFn.const 0).add ((UnaryFn.const 1).add (factorHomogeneousComposeDepth_unary hq degree))

/-- A fixed Gaussian fraction operation has unary-computable depth in the word exponent. -/
theorem factorGaussianFractionDepth_unary {q : List Bool → ℕ} (hq : UnaryFn q)
    (op : GaussianFractionOperation) :
    UnaryFn (fun x => (gaussianFractionSchedule (q x) op).depth) := by
  let S := fun x => gaussianFractionSource (q x)
  let route := fun x => wordProductFactorRoute (q x)
    (fun row term factor => fractionOperandGate (q x) (op.factor row term factor))
  have hS : UnaryFn (fun x => (S x).depth) := UnaryFn.const 0
  exact (wordProductSumsDepth_unary hq hS route).add ((UnaryFn.const 1).add (UnaryFn.const 0))

/-- The Gaussian fraction powering depth is computable in unary from the word and term exponents. -/
theorem factorGaussianFractionPowerDepth_unary {q t : List Bool → ℕ} (hq : UnaryFn q)
    (ht : UnaryFn t)
    (exponent : List Bool → ℕ) : UnaryFn
      (fun x => (gaussianFractionPowerSchedule (q x) (t x) (exponent x)).depth) := by
  let c := UnaryFn.const
  exact (c 0).add ((c 1).add ((c 0).add (ht.mul ((factorGaussianFractionDepth_unary hq .mul).add
    (c 1)))))

open Lean Meta Elab Tactic in
/-- Depth lemmas indexed by the head constant of the schedule. -/
def factorDepthTable : List (Name × Name) :=
  [(``LayerSchedule.routeInto, ``routeIntoDepth_unary),
   (``LayerSchedule.parallelPair, ``parallelPairDepth_unary),
   (``broadcastFamily, ``broadcastFamilyDepth_unary),
   (``bitSource, ``factorBitSourceDepth_unary),
   (``LayerSchedule.replicate, ``factorReplicateDepth_unary),
   (``wordSumSchedule, ``wordSumDepth_unary),
   (``wordProductBank, ``wordProductBankDepth_unary),
   (``productSchedule, ``productDepth_unary),
   (``powerSchedule, ``factorModularPowerDepth_unary),
   (``carryAdderSchedule, ``factorCarryAdderDepth_unary),
   (``PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule,
     ``PolynomialSystems.Berkowitz.berkowitzDeterminantDepth_unary),
   (``parallelDivisionSchedule, ``parallelDivisionDepth_unary),
   (``gaussianFractionSchedule, ``factorGaussianFractionDepth_unary),
   (``gaussianFractionPowerSchedule, ``factorGaussianFractionPowerDepth_unary),
   (``taylorShiftSchedule, ``factorTaylorShiftDepth_unary),
   (``homogeneousComposeSchedule, ``factorHomogeneousComposeDepth_unary),
   (``gaussianGeometricPowerSchedule, ``factorGaussianGeometricPowerDepth_unary),
   (``weightedRationalPower, ``factorWeightedRationalPowerDepth_unary),
   (``weightedPowerSchedule, ``weightedPowerDepth_unary),
   (``gaussianSumFromRecords, ``gaussianSumFromRecordsDepth_unary),
   (``wordProductSums, ``wordProductSumsDepth_unary),
   (``binaryTreeSchedule, ``binaryTreeScheduleDepth_unary)]

open Lean Meta Elab Tactic in
/-- One structural step on a goal `UnaryFn (fun x => e)`: split arithmetic, apply the lemma of the
head combinator of a depth, or unfold the head of the schedule once. -/
def factorDepthStep (g : MVarId) : MetaM (Option (List MVarId)) := g.withContext do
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
      match factorDepthTable.lookup c with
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
def factorDepthHyp (g : MVarId) : MetaM Bool := g.withContext do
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
partial def factorDepthLoop (fuel : ℕ) (work : List MVarId) (left : Array MVarId) :
    MetaM (Array MVarId) := do
  match fuel, work with
  | 0, _ => return left ++ work.toArray
  | _, [] => return left
  | fuel + 1, g :: rest =>
    if ← g.isAssigned then return ← factorDepthLoop fuel rest left
    if ← factorDepthHyp g then return ← factorDepthLoop fuel rest left
    match ← factorDepthStep g with
    | some gs => factorDepthLoop fuel (gs ++ rest) left
    | none =>
      if ← (try g.assumptionCore catch _ => pure false) then factorDepthLoop fuel rest left
      else factorDepthLoop fuel rest (left.push g)

open Lean Meta Elab Tactic in
/-- Structural unary-depth tactic for layer schedules. -/
elab (name := factorDepthTactic) "factor_depth" : tactic => do
  let gs ← getGoals
  let left ← factorDepthLoop 100000 gs #[]
  let left ← left.filterM fun g => do return !(← g.isAssigned)
  setGoals left.toList

end RelativizedClasses
