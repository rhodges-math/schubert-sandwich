import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.PrefixRead
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Coefficients.InitDirectory
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Coefficients.InitResources
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.InitialBudget
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.BooleanStackBase

/-! # A shared schedule for coefficients and truth at every quantifier prefix -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Decode the canonical expanded shape word when the number of blocks fits the limit. -/
theorem qeExpandedShape_code (limit : ℕ) (shape : RealQEShape) (h : shape.blocks.length ≤ limit) :
    qeExpandedShape limit (qeExpandedShapeWord limit shape.wire) = shape :=
  (qeExpandedShape_expanded limit shape.wire).trans (qeDecodedShape_wire shape limit h)

/-- Both circuits advance in the same projection order and keep a common mathematical state. -/
structure RenegarPrefixSchedule (limit stage : ℕ) where
  /-- The coefficient circuit at this projection stage, indexed by shape. -/
  coefficients : List Bool → LayerSchedule
  /-- The predicate circuit at the same stage, indexed by shape. -/
  predicate : List Bool → LayerSchedule
  coefficientDirectory : LayerDirectory coefficients
  predicateDirectory : LayerDirectory predicate
  coefficientDepth : UnaryFn (fun x => (coefficients x).depth)
  predicateDepth : UnaryFn (fun x => (predicate x).depth)
  coefficientLiterals : ∀ x, (coefficients x).literalCount = (qeExpandedShape limit x).literalLength
  predicateLiterals : ∀ x, let shape := qeExpandedShape limit x
    (predicate x).literalCount = 1 + 2 * (renegarAugmentedParameters limit shape stage).tests +
      renegarImportRetained shape
  predicateResult : ∀ x, (predicate x).resultCount = 1
  coefficientResult : ∀ x, let shape := qeExpandedShape limit x
    let q := renegarSturmWordExponent limit shape
    (coefficients x).resultCount =
      (renegarAugmentedParameters limit shape stage).tests * (2 ^ q * 2 ^ q) + renegarImportRetained
        shape
  reads : ∀ (formula : RealQEFormula) (degree width : ℕ),
    formula.blocks.length ≤ limit → formula.Fits degree width →
    let shape := formula.shape degree width
    let packet := qeExpandedShapeWord limit shape.wire
    ∃ S : BlockState (renegarRemainingBlocks shape stage),
      RenegarPrefixRead formula degree width (renegarSturmWordExponent limit shape)
        (renegarSturmRadix limit shape) (coefficients packet) (predicate packet)
        (renegarAugmentedParameters limit shape stage) S

/-- Build the coefficient importer and Boolean predicate for the initial quantifier prefix. -/
theorem renegarPrefixSchedule_initial (limit : ℕ) : Nonempty (RenegarPrefixSchedule limit 0) := by
  let shape := qeExpandedShape limit
  let q x := renegarSturmWordExponent limit (shape x)
  let base x := renegarSturmRadix limit (shape x)
  let coefficients x := renegarInitSchedule (shape x) (q x) (q x) (base x)
  let predicate x := qeBooleanStackBaseSchedule (shape x)
  let hq := qeExpandedSturmWordExponent_unary limit
  have hTime : UnaryFn (fun x => (coefficients x).depth) :=
    (((UnaryFn.const 2).mul hq).add (.const 19)).of_eq fun x =>
      (renegarInitSchedule_depth (shape x) (q x) (q x) (base x)).symm
  refine ⟨⟨coefficients, predicate, renegarInitSchedule_directory limit hq hq
    (qeExpandedSturmRadix_field limit),
    qeBooleanStackBase_directory limit, hTime, qeBooleanStackBase_unaryDepth limit,
    fun _ => rfl, fun x => qeBooleanStackBase_literalCount (shape x),
    fun x => qeBooleanStackBase_resultCount (shape x), fun _ => rfl, ?_⟩⟩
  intro formula degree width hBlock hFit s packet
  let S := BlockState.ofFormula formula
  let q₀ := renegarSturmWordExponent limit s
  let r := renegarSturmRadix limit s
  let A := renegarInitSchedule s q₀ q₀ r
  let T := qeBooleanStackBaseSchedule s
  have hShape : shape packet = s := qeExpandedShape_code limit s hBlock
  have hA : coefficients packet = A := by simp only [coefficients, q, base, hShape, A, q₀, r]
  have hT : predicate packet = T := by simp only [predicate, hShape, T]
  rw [hA, hT]
  have hBlocks : formula.blocks = renegarRemainingBlocks s 0 := by
    simp only [renegarRemainingBlocks, Nat.sub_zero, List.take_length]
    rfl
  obtain ⟨hRadix, hDegree⟩ := renegarSturmRadix_initialBounds limit s
  have hData : RenegarPrefixRead formula degree width q₀ r A T (renegarAugmentedParameters
    limit s 0) S := by
    refine ⟨formula.initial_blockParameters_describes degree width hFit, ?_, ?_, ?_, fun _ => rfl⟩
    · exact renegarInitSchedule_samplingLiftReader formula degree width q₀ r hFit hRadix hDegree
    · intro j
      have h := renegarInitSchedule_retained formula degree width q₀ q₀ r hFit j
      dsimp only at h
      rw [LayerSchedule.eval_eq_contents] at h
      exact h
    · exact qeBooleanStackBase_signTruth formula degree width
  exact ⟨hBlocks ▸ S, hData.cast hBlocks⟩

end RelativizedClasses
