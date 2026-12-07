import SchubertSandwich.Paper.SourceCenterCoefficients
import SchubertSandwich.Paper.CanonicalStreamJets

/-! # Certified source-center entry errors

The concrete numerator theorem is evaluated at the existing grid center.
Canonical basis and frame transport identify its exact scalar jet component.
-/

noncomputable section

namespace Sandwich

open Encodings CompactIncidence RationalRotations DyadicEvaluation
open scoped Matrix.Norms.Frobenius

attribute [local irreducible] inputDimension

private theorem cubeCenter_stream_point (z : List Bool) (h : ValidPermutationTriple z)
    (hb : inputIsBalanced z) (p : ℕ) (index : CubeIndex (inputDimension z) p) :
    (fun k : Fin (inputWords z h).dimension =>
      (((cubeCenterInputNumerator (inputDimension z) p index k.val : ℚ) /
        ((2 ^ (p + 1) : ℕ) : ℚ) : ℚ) : ℝ)) =
      schubertSourceReindex (inputPermutation 0 z h) (inputPermutation 1 z h)
        (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb)
        (fun i => (dyadicCubeCenter (inputDimension z) p index i : ℝ)) := by
  funext k
  let i := finCongr (inputWords_dimension z h hb) k
  have hfrac := congrArg (fun q : ℚ => (q : ℝ))
    (cubeCenterInputNumerator_fraction (inputDimension z) p index i)
  convert hfrac using 1 <;> rfl

/-- The parsed numerator approximates the selected canonical value or Jacobian entry. -/
theorem cubeCenterEntry_component_error (imag third : Bool) (z : List Bool)
    (h : ValidPermutationTriple z) (hb : inputIsBalanced z) (p : ℕ)
    (index : CubeIndex (inputDimension z) p) (order : Fin 3) (ho : order.val < 2)
    (u v : Fin (coordinateDimension (inputDimension z))) (i j : Fin (inputDimension z)) :
    |(cubeCenterEntry imag third z p index
        (if order.val = 0 then 0 else u.val + 1) i j : ℝ) -
      (if imag then
        (jetComponent (secondJet
          (fun k : Fin (coordinateDimension (inputDimension z)) => Pi.single k 1)
          (fun x => (if third then
            (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
              (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) x).2
            else (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
              (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) x).1) i j)
          (fun k => (dyadicCubeCenter (inputDimension z) p index k : ℝ))) order u v).im
        else (jetComponent (secondJet
          (fun k : Fin (coordinateDimension (inputDimension z)) => Pi.single k 1)
          (fun x => (if third then
            (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
              (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) x).2
            else (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
              (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) x).1) i j)
          (fun k => (dyadicCubeCenter (inputDimension z) p index k : ℝ))) order u v).re)| <
      ((2 : ℝ) ^ cubeEvaluationPrecision (inputDimension z) p)⁻¹ := by
  let n := inputDimension z
  let numer := cubeCenterInputNumerator n p index
  let t := fun _ : ℕ => 2 ^ (p + 1)
  let x := fun k => (dyadicCubeCenter n p index k : ℝ)
  let e := finCongr (inputWords_dimension z h hb)
  let rawu := e.symm u
  let rawv := e.symm v
  let row := Fin.revPerm (inputPermutation 0 z h i)
  let ri := finProdFinEquiv ((if imag then 1 else 0 : Fin 2), row)
  let rj := finProdFinEquiv ((0 : Fin 2), j)
  have hfits (k : ℕ) : |numer k| ≤ (2 : ℤ) ^ (p + 1) ∧
      t k ≤ 2 ^ (p + 1) :=
    ⟨cubeCenterInputNumerator_bound n p index k, le_rfl⟩
  have hpos (k : ℕ) : 0 < t k := (by dsimp [t]; positivity)
  have hθ (k : ℕ) :
      |(((numer k : ℚ) / t k : ℚ) : ℝ)| ≤ 1 := by
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, abs_div,
      show |(t k : ℝ)| = t k from abs_of_nonneg (Nat.cast_nonneg _)]
    apply (div_le_iff₀ (by exact_mod_cast hpos k)).mpr
    rw [one_mul]
    exact_mod_cast (hfits k).1
  have he := inputStreamNumerator_error third z h (cubeEvaluationPrecision n p)
    (p + 1) numer t hfits hpos
    (fun k _ => hθ (streamAngular third z k)) order rawu rawv ri rj
  rw [cubeCenter_stream_point z h hb p index, realified_jet_component] at he
  have hj := (secondJet_matrix_entry
    (fun k : Fin (inputWords z h).dimension => Pi.single k 1)
    (contDiff_inputStreamProduct 2 third z h)
    (schubertSourceReindex (inputPermutation 0 z h) (inputPermutation 1 z h)
      (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) x) row j).symm
  change matrixEntryJet _ row j = _ at hj
  rw [hj] at he
  have hc : jetComponent (secondJet
      (fun k : Fin (coordinateDimension n) => Pi.single k 1)
      (fun y => (if third then
        (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
          (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) y).2
        else (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
          (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) y).1) i j) x) order u v =
      jetComponent (secondJet (fun k : Fin (inputWords z h).dimension => Pi.single k 1)
        (fun y => inputStreamProduct third z h y row j)
        (schubertSourceReindex (inputPermutation 0 z h) (inputPermutation 1 z h)
          (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) x)) order rawu rawv := by
    cases third
    · exact canonical_first_stream_component z h hb x order u v i j
    · exact canonical_second_stream_component z h hb x order u v i j
  rw [← hc] at he
  have hquery : finiteJetIndex (2 * n) (inputWords z h).dimension order rawu rawv ri rj =
      natJetIndex (2 * n) (if order.val = 0 then 0 else u.val + 1) ri.val rj.val := by
    unfold finiteJetIndex
    congr 1
    fin_cases order
    · rfl
    · rfl
    · norm_num at ho
  rw [hquery] at he
  have hnum := congrArg (fun d => inputStreamNumerator third z d
    (natJetIndex (2 * n) (if order.val = 0 then 0 else u.val + 1) ri.val rj.val)
    (cubeEvaluationPrecision n p) numer t) (inputWords_dimension z h hb)
  rw [hnum] at he
  simpa only [cubeCenterEntry_valid imag third z h p index, one_div, inv_pow] using he

end Sandwich
