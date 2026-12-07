import SchubertSandwich.Paper.DyadicPointEvaluation
import SchubertSandwich.Paper.CanonicalStreamJets
import SchubertSandwich.CompactIncidence.DyadicPeriodicity

/-! # Derivative accuracy at general signed dyadic points

The sole input normalizer fixes every radius and reduces only angular
numerators. Exact periodicity then transfers every certified second-jet
component back to the original signed dyadic point.
-/

noncomputable section

namespace Sandwich

open Encodings CompactIncidence RationalRotations DyadicEvaluation Complexity
open scoped Matrix.Norms.Frobenius

attribute [local irreducible] inputDimension inputWordLength inputWordLabel inputOccurrenceCount
  factorStreamLength streamAngular streamRadial streamActive streamIsPhase

/-- Every selected factor angle has normalized absolute value at most one. -/
theorem dyadicPointInput_angle_bound (third : Bool) (z : List Bool)
    (exponent L : ℕ) (point : List Bool) (k : ℕ) :
    |(((dyadicPointInputNumerator z exponent L point (streamAngular third z k) : ℚ) /
      ((2 ^ exponent : ℕ) : ℚ) : ℚ) : ℝ)| ≤ 1 := by
  have hangular : ¬streamAngular third z k < inputOccurrenceCount z := by
    cases hp : streamIsPhase third z k with
    | false => rw [streamAngular_eq_polar third z hp]; omega
    | true => rw [streamAngular_eq_phase third z hp]; omega
  rw [dyadicPointInputNumerator, dyadicNormalizeInteger, ite_eq_right hangular]
  have hrange : (0 : ℝ) ≤
      ((boundedIntegerListEntry L (streamAngular third z k) point % (2 : ℤ) ^ exponent : ℤ) : ℝ) ∧
      ((boundedIntegerListEntry L (streamAngular third z k) point % (2 : ℤ) ^ exponent : ℤ) : ℝ) <
        (2 : ℝ) ^ exponent := by
    exact_mod_cast And.intro
      (Int.emod_nonneg (boundedIntegerListEntry L (streamAngular third z k) point)
        (by positivity : (2 : ℤ) ^ exponent ≠ 0))
      (Int.emod_lt_of_pos (boundedIntegerListEntry L (streamAngular third z k) point)
        (by positivity : (0 : ℤ) < 2 ^ exponent))
  push_cast
  rw [abs_of_nonneg (div_nonneg hrange.1 (by positivity))]
  exact ((div_lt_one (by positivity : (0 : ℝ) < 2 ^ exponent)).mpr hrange.2).le

private theorem dyadicPoint_stream_point (z : List Bool) (h : ValidPermutationTriple z)
    (hb : inputIsBalanced z) (exponent : ℕ)
    (p : Fin (coordinateDimension (inputDimension z)) → ℤ) :
    (fun k : Fin (inputWords z h).dimension =>
      (((dyadicPointInputNumerator z exponent
        (dyadicPointBitBudget exponent (DataEncode.bitstringEncode (List.ofFn p)))
        (DataEncode.bitstringEncode (List.ofFn p)) k.val : ℚ) /
        ((2 ^ exponent : ℕ) : ℚ) : ℚ) : ℝ)) =
      schubertSourceReindex (inputPermutation 0 z h) (inputPermutation 1 z h)
        (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb)
        (fun i => (dyadicNormalizeNumerator (inputDimension z * (inputDimension z - 1))
          exponent p i : ℝ) / (2 : ℝ) ^ exponent) := by
  funext k
  let i := finCongr (inputWords_dimension z h hb) k
  have hp := dyadicPointInputNumerator_encode_budget z exponent p i
  rw [inputOccurrenceCount_eq_balanced z h hb] at hp
  have hf := congrArg (fun q : ℤ => (q : ℝ) / (2 : ℝ) ^ exponent) hp
  push_cast
  convert hf using 1 <;> rfl

private theorem normalized_entry_jet (third : Bool) (z : List Bool)
    (h : ValidPermutationTriple z) (hb : inputIsBalanced z) (exponent : ℕ)
    (p : Fin (coordinateDimension (inputDimension z)) → ℤ) (i j : Fin (inputDimension z)) :
    let f := fun x => (if third then
      (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
        (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) x).2
      else (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
        (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) x).1) i j
    secondJet (fun k : Fin (coordinateDimension (inputDimension z)) => Pi.single k 1) f
        (fun k => (dyadicNormalizeNumerator (inputDimension z * (inputDimension z - 1))
          exponent p k : ℝ) / (2 : ℝ) ^ exponent) =
      secondJet (fun k : Fin (coordinateDimension (inputDimension z)) => Pi.single k 1) f
        (fun k => (p k : ℝ) / (2 : ℝ) ^ exponent) := by
  dsimp only
  let W := schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
    (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb)
  let proj := if third then ContinuousLinearMap.snd ℝ
    (Matrix (Fin (inputDimension z)) (Fin (inputDimension z)) ℂ)
    (Matrix (Fin (inputDimension z)) (Fin (inputDimension z)) ℂ) else
    ContinuousLinearMap.fst ℝ (Matrix (Fin (inputDimension z)) (Fin (inputDimension z)) ℂ)
      (Matrix (Fin (inputDimension z)) (Fin (inputDimension z)) ℂ)
  let L := (matrixEntryCLM i j).comp proj
  have hfun : (fun x => (if third then (W x).2 else (W x).1) i j) = fun x => L (W x) := by
    cases third <;> rfl
  have hW : ContDiff ℝ 2 W := contDiff_schubertIncidence 2 _ _ _ _
  have hperiod := (schubertJets_dyadicNormalize (inputPermutation 0 z h)
    (inputPermutation 1 z h) (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb)
    (fun k : Fin (coordinateDimension (inputDimension z)) => Pi.single k 1) exponent p).1
  let xN := fun k => (dyadicNormalizeNumerator (inputDimension z * (inputDimension z - 1))
    exponent p k : ℝ) / (2 : ℝ) ^ exponent
  let x := fun k => (p k : ℝ) / (2 : ℝ) ^ exponent
  let dirs : Fin (coordinateDimension (inputDimension z)) →
      Fin (coordinateDimension (inputDimension z)) → ℝ := fun k => Pi.single k 1
  have hp : secondJet dirs W xN = secondJet dirs W x := hperiod
  change secondJet _ (fun x => (if third then (W x).2 else (W x).1) i j) _ = _
  rw [hfun]
  exact (secondJet_linear_comp dirs L (hW.differentiable (by norm_num))
    ((hW.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) xN).trans
      ((congrArg (fun J => J.map L) hp).trans
        (secondJet_linear_comp dirs L (hW.differentiable (by norm_num))
          ((hW.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x).symm)

/-- The computed-budget word approximates every framed canonical matrix jet entry
at an arbitrary signed dyadic source point, without a radial or numerator-size premise. -/
theorem dyadicPointEntryWords_error (imag third : Bool) (z : List Bool)
    (h : ValidPermutationTriple z) (hb : inputIsBalanced z) (exponent accuracy : ℕ)
    (p : Fin (coordinateDimension (inputDimension z)) → ℤ) (order : Fin 3)
    (u v : Fin (coordinateDimension (inputDimension z))) (i j : Fin (inputDimension z)) :
    let point := DataEncode.bitstringEncode (List.ofFn p)
    let L := dyadicPointBitBudget exponent point
    |(rationalWordValue (dyadicPointWorkingWidth third z accuracy L)
        (dyadicPointEntryWords imag third z exponent accuracy L point
          (finiteJetComponentCode (coordinateDimension (inputDimension z)) order u v)
          i.val j.val) : ℝ) -
      (if imag then
        (jetComponent (secondJet
          (fun k : Fin (coordinateDimension (inputDimension z)) => Pi.single k 1)
          (fun x => (if third then
            (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
              (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) x).2
            else (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
              (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) x).1) i j)
          (fun k => (p k : ℝ) / (2 : ℝ) ^ exponent)) order u v).im
      else
        (jetComponent (secondJet
          (fun k : Fin (coordinateDimension (inputDimension z)) => Pi.single k 1)
          (fun x => (if third then
            (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
              (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) x).2
            else (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
              (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) x).1) i j)
          (fun k => (p k : ℝ) / (2 : ℝ) ^ exponent)) order u v).re)| <
      ((2 : ℝ) ^ accuracy)⁻¹ := by
  dsimp only
  let n := inputDimension z
  let point := DataEncode.bitstringEncode (List.ofFn p)
  let L := dyadicPointBitBudget exponent point
  let pn := dyadicPointInputNumerator z exponent L point
  let t := fun _ : ℕ => 2 ^ exponent
  let xN := fun k => (dyadicNormalizeNumerator (n * (n - 1)) exponent p k : ℝ) /
    (2 : ℝ) ^ exponent
  let e := finCongr (inputWords_dimension z h hb)
  let rawu := e.symm u
  let rawv := e.symm v
  let row := Fin.revPerm (inputPermutation 0 z h i)
  let ri := finProdFinEquiv ((if imag then 1 else 0 : Fin 2), row)
  let rj := finProdFinEquiv ((0 : Fin 2), j)
  have hexponent : exponent ≤ L := Nat.le_max_left _ _
  have hfits (k : ℕ) : |pn k| ≤ (2 : ℤ) ^ L ∧ t k ≤ 2 ^ L :=
    ⟨dyadicPointInputNumerator_abs_le z exponent L point k hexponent,
      Nat.pow_le_pow_right (by norm_num) hexponent⟩
  have hpos (k : ℕ) : 0 < t k := by dsimp only [t]; positivity
  have he := inputStreamNumerator_error third z h accuracy L pn t hfits hpos
    (fun k _ => dyadicPointInput_angle_bound third z exponent L point k)
    order rawu rawv ri rj
  rw [dyadicPoint_stream_point z h hb exponent p, realified_jet_component] at he
  have hj := (secondJet_matrix_entry
    (fun k : Fin (inputWords z h).dimension => Pi.single k 1)
    (contDiff_inputStreamProduct 2 third z h)
    (schubertSourceReindex (inputPermutation 0 z h) (inputPermutation 1 z h)
      (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) xN) row j).symm
  change matrixEntryJet _ row j = _ at hj
  rw [hj] at he
  have hc : jetComponent (secondJet
      (fun k : Fin (coordinateDimension n) => Pi.single k 1)
      (fun y => (if third then
        (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
          (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) y).2
        else (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
          (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) y).1) i j) xN) order u v =
      jetComponent (secondJet (fun k : Fin (inputWords z h).dimension => Pi.single k 1)
        (fun y => inputStreamProduct third z h y row j)
        (schubertSourceReindex (inputPermutation 0 z h) (inputPermutation 1 z h)
          (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb) xN)) order rawu rawv := by
    cases third
    · exact canonical_first_stream_component z h hb xN order u v i j
    · exact canonical_second_stream_component z h hb xN order u v i j
  rw [← hc, normalized_entry_jet third z h hb exponent p i j] at he
  have hquery : finiteJetIndex (2 * n) (inputWords z h).dimension order rawu rawv ri rj =
      natJetIndex (2 * n) (finiteJetComponentCode (coordinateDimension n) order u v)
        ri.val rj.val := by
    unfold finiteJetIndex finiteJetComponentCode
    fin_cases order
    · rfl
    · rfl
    · change natJetIndex (2 * n)
        (1 + (inputWords z h).dimension + rowMajorIndex u.val v.val (inputWords z h).dimension)
          ri.val rj.val = _
      rw [inputWords_dimension z h hb]
      rfl
  rw [hquery] at he
  have hnum := congrArg (fun d => inputStreamNumerator third z d
    (natJetIndex (2 * n) (finiteJetComponentCode (coordinateDimension n) order u v)
      ri.val rj.val) accuracy pn t) (inputWords_dimension z h hb)
  rw [hnum] at he
  rw [dyadicPointEntryWords_value imag third z exponent accuracy L point _ i.val j.val hexponent]
  have hframe : dyadicPointEntryNumerator imag third z exponent accuracy L point
      (finiteJetComponentCode (coordinateDimension n) order u v) i.val j.val =
      inputStreamNumerator third z (coordinateDimension n)
        (natJetIndex (2 * n) (finiteJetComponentCode (coordinateDimension n) order u v)
          ri.val rj.val) accuracy pn t := by
    unfold dyadicPointEntryNumerator
    rw [inputRhoRow_eq_rev z h i]
    cases imag <;> simp [ri, rj, row, finProdFinEquiv, n, pn, t, Nat.add_comm]
  rw [hframe]
  simpa only [one_div, inv_pow] using he

end Sandwich
