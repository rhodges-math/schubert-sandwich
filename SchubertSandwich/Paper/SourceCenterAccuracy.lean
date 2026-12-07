import SchubertSandwich.Paper.SourceCenterCoefficients
import SchubertSandwich.Paper.SourceCenterEntryErrors
import SchubertSandwich.Paper.AffinePrecision
import SchubertSandwich.CompactIncidence.SchubertMap
import SchubertSandwich.CompactIncidence.BranchTrace

/-! # Accuracy of the source-center coefficient record

Certified framed entry errors pass through the linear target projection.
The Jacobian row sums and unitary trace formula consume the evaluator guards.
-/

noncomputable section

namespace Sandwich

open CompactIncidence CubeCovers RationalRotations
open scoped Matrix.Norms.Frobenius

section EntryAssembly

variable {n : ℕ} (u v w : Equiv.Perm (Fin n))
  (hb : Schubert.FinPermutation.length w =
    Schubert.FinPermutation.length u + Schubert.FinPermutation.length v)
  (p : ℕ) (x : Fin (2 * (n * n)) → ℝ)

local notation "W" => schubertIncidence u v w hb
local notation "ε" => ((2 : ℝ) ^ cubeEvaluationPrecision n p)⁻¹

private theorem coords_derivative_eq (y : Fin (2 * (n * n)) → ℝ) :
    fderiv ℝ (schubertCoords u v w hb) x y = targetCoords (fderiv ℝ W x y) := by
  exact fderiv_linear_comp_apply targetCoordsCLM
    ((contDiff_schubertIncidence 1 u v w hb).differentiable (by norm_num) x) y

private theorem marker_trace_eq : schubertBranchMarker u v w hb x = matrixTraceMarker (W x) := by
  obtain ⟨hfirst, hsecond⟩ := schubertIncidence_mem_unitaryGroup u v w hb x
  change squaredIdentityDistance (W x).1 + squaredIdentityDistance (W x).2 = _
  rw [squaredIdentityDistance_unitary_trace hfirst, squaredIdentityDistance_unitary_trace hsecond]
  simp only [matrixTraceMarker, realTraceCLM_apply]
  ring

private theorem entry_derivative_eq (third : Bool) (i j : Fin n)
    (y : Fin (2 * (n * n)) → ℝ) :
    fderiv ℝ (fun x => (if third then (W x).2 else (W x).1) i j) x y =
      (if third then (fderiv ℝ W x y).2 else (fderiv ℝ W x y).1) i j := by
  let L : (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) →L[ℝ] ℂ :=
    (matrixEntryCLM i j).comp (if third then ContinuousLinearMap.snd ℝ _ _
      else ContinuousLinearMap.fst ℝ _ _)
  have he := fderiv_linear_comp_apply L
    ((contDiff_schubertIncidence 1 u v w hb).differentiable (by norm_num) x) y
  cases third <;> exact he

/-- Framed scalar entry errors imply all three Schubert coefficient error bounds. -/
private theorem schubert_entries_approximates
    (valueRe valueIm : Fin 2 → Matrix (Fin n) (Fin n) ℚ)
    (firstRe firstIm : Fin (2 * (n * n)) → Fin 2 → Matrix (Fin n) (Fin n) ℚ)
    (hvalueRe : ∀ b i j,
      |(valueRe b i j : ℝ) - ((if b = 0 then (W x).1 else (W x).2) i j).re| ≤ ε)
    (hvalueIm : ∀ b i j,
      |(valueIm b i j : ℝ) - ((if b = 0 then (W x).1 else (W x).2) i j).im| ≤ ε)
    (hfirstRe : ∀ col b i j, |(firstRe col b i j : ℝ) -
      ((if b = 0 then (fderiv ℝ W x (Pi.single col 1)).1
        else (fderiv ℝ W x (Pi.single col 1)).2) i j).re| ≤ ε)
    (hfirstIm : ∀ col b i j, |(firstIm col b i j : ℝ) -
      ((if b = 0 then (fderiv ℝ W x (Pi.single col 1)).1
        else (fderiv ℝ W x (Pi.single col 1)).2) i j).im| ≤ ε) :
    (rationalCoefficientData valueRe valueIm firstRe firstIm).Approximates
      (schubertCoords u v w hb) (schubertBranchMarker u v w hb) x (((2 : ℝ) ^ (3 * p))⁻¹) := by
  have hε : 0 ≤ ε := inv_nonneg.mpr (pow_nonneg (by norm_num) _)
  let data := rationalCoefficientData valueRe valueIm firstRe firstIm
  let F := schubertCoords u v w hb
  let D := data.realLinear - fderiv ℝ F x
  have hval : ‖data.realValue - F x‖ ≤ ε :=
    rationalTargetCoords_error (W x) valueRe valueIm ε hε hvalueRe hvalueIm
  have hcols (col : Fin (2 * (n * n))) : ‖D (Pi.single col 1)‖ ≤ ε := by
    dsimp only [D, F, data]
    rw [sub_apply, rationalCoefficientData.linear_single, coords_derivative_eq]
    exact rationalTargetCoords_error (fderiv ℝ W x (Pi.single col 1))
      (firstRe col) (firstIm col) ε hε (hfirstRe col) (hfirstIm col)
  have hcenter : ‖data.realValue - F x‖ ≤ ((2 : ℝ) ^ (3 * p))⁻¹ ∧
      ‖D‖ ≤ ((2 : ℝ) ^ (3 * p))⁻¹ := by
    by_cases hn : 0 < n
    · exact cubeCenterErrors_le hn _ _ hval hcols
    · have hD : ‖D‖ ≤ 0 := by
        apply ContinuousLinearMap.opNorm_le_bound _ (le_refl (0 : ℝ))
        intro a
        have hn' : n = 0 := by omega
        have hdim : 2 * (n * n) = 0 := by simp [hn']
        have hv : D a = 0 := by
          funext i
          exact (Nat.not_lt_zero i.val (hdim ▸ i.isLt)).elim
        rw [hv, norm_zero, zero_mul]
      exact ⟨hval.trans (cubeEvaluation_error_le_target n p), hD.trans (by positivity)⟩
  have hm : |(data.marker : ℝ) - schubertBranchMarker u v w hb x| ≤ 4 * n * ε := by
    rw [marker_trace_eq]
    exact rationalTraceMarker_error (W x) valueRe ε hvalueRe
  refine ⟨?_, ?_, ?_⟩
  · simpa only [data, F, norm_sub_rev] using hcenter.1
  · simpa only [D, data, F, norm_sub_rev] using hcenter.2
  · simpa only [data, abs_sub_comm] using hm.trans (cubeEvaluation_marker_error_le n p)

end EntryAssembly

open Encodings DyadicEvaluation

private theorem center_value_error (imag third : Bool) (z : List Bool)
    (h : ValidPermutationTriple z) (hb : inputIsBalanced z) (p : ℕ)
    (index : CubeIndex (inputDimension z) p) (i j : Fin (inputDimension z)) :
    |(cubeCenterEntry imag third z p index 0 i j : ℝ) -
      (if imag then (if third then
        (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
          (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb)
          (fun k => (dyadicCubeCenter (inputDimension z) p index k : ℝ))).2 i j
        else (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
          (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb)
          (fun k => (dyadicCubeCenter (inputDimension z) p index k : ℝ))).1 i j).im
      else (if third then
        (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
          (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb)
          (fun k => (dyadicCubeCenter (inputDimension z) p index k : ℝ))).2 i j
        else (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
          (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb)
          (fun k => (dyadicCubeCenter (inputDimension z) p index k : ℝ))).1 i j).re)| ≤
      ((2 : ℝ) ^ cubeEvaluationPrecision (inputDimension z) p)⁻¹ := by
  have hn : 0 < inputDimension z := by have := i.isLt; omega
  have hd : 0 < coordinateDimension (inputDimension z) := coordinateDimension_pos hn
  let dummy : Fin (coordinateDimension (inputDimension z)) := ⟨0, hd⟩
  have he := cubeCenterEntry_component_error imag third z h hb p index 0
    (by norm_num) dummy dummy i j
  cases third <;> simpa only [jetComponent, Fin.val_zero, ite_true, ite_false,
    Bool.false_eq_true, secondJet_value] using he.le

private theorem center_first_error (imag third : Bool) (z : List Bool)
    (h : ValidPermutationTriple z) (hb : inputIsBalanced z) (p : ℕ)
    (index : CubeIndex (inputDimension z) p)
    (col : Fin (coordinateDimension (inputDimension z))) (i j : Fin (inputDimension z)) :
    |(cubeCenterEntry imag third z p index (col.val + 1) i j : ℝ) -
      (if imag then (if third then
        (fderiv ℝ (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
          (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb))
          (fun k => (dyadicCubeCenter (inputDimension z) p index k : ℝ)) (Pi.single col 1)).2 i j
        else (fderiv ℝ (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
          (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb))
          (fun k => (dyadicCubeCenter (inputDimension z) p index k : ℝ))
          (Pi.single col 1)).1 i j).im
      else (if third then
        (fderiv ℝ (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
          (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb))
          (fun k => (dyadicCubeCenter (inputDimension z) p index k : ℝ)) (Pi.single col 1)).2 i j
        else (fderiv ℝ (schubertIncidence (inputPermutation 0 z h) (inputPermutation 1 z h)
          (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb))
          (fun k => (dyadicCubeCenter (inputDimension z) p index k : ℝ))
          (Pi.single col 1)).1 i j).re)| ≤
      ((2 : ℝ) ^ cubeEvaluationPrecision (inputDimension z) p)⁻¹ := by
  have he := cubeCenterEntry_component_error imag third z h hb p index 1
    (by norm_num) col col i j
  simp only [jetComponent, Fin.val_one, one_ne_zero, ite_false, secondJet_first] at he
  rw [entry_derivative_eq] at he
  cases third <;> simpa only [Bool.false_eq_true, ite_false, ite_true] using he.le

/-- The concrete source-center record approximates the canonical F, DF and marker. -/
theorem cubeCenterCoefficientData_accurate (z : List Bool) (h : ValidPermutationTriple z)
    (hb : inputIsBalanced z) (p : ℕ) (index : CubeIndex (inputDimension z) p) :
    (cubeCenterCoefficientData z p index).Approximates
      (schubertCoords (inputPermutation 0 z h) (inputPermutation 1 z h)
        (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb))
      (schubertBranchMarker (inputPermutation 0 z h) (inputPermutation 1 z h)
        (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb))
      (fun k => (dyadicCubeCenter (inputDimension z) p index k : ℝ))
      (((2 : ℝ) ^ (3 * p))⁻¹) := by
  unfold cubeCenterCoefficientData
  apply schubert_entries_approximates
    (inputPermutation 0 z h) (inputPermutation 1 z h) (inputPermutation 2 z h)
    ((inputIsBalanced_iff z h).mp hb) p
  · intro b i j
    have he := center_value_error false (decide (b.val ≠ 0)) z h hb p index i j
    fin_cases b <;> simpa using he
  · intro b i j
    have he := center_value_error true (decide (b.val ≠ 0)) z h hb p index i j
    fin_cases b <;> simpa using he
  · intro col b i j
    have he := center_first_error false (decide (b.val ≠ 0)) z h hb p index col i j
    fin_cases b <;> simpa using he
  · intro col b i j
    have he := center_first_error true (decide (b.val ≠ 0)) z h hb p index col i j
    fin_cases b <;> simpa using he

/-- The general center evaluator is used unchanged at the selected witness subdivision. -/
theorem sourceCenterCoefficientData_accurate (z : List Bool) (h : ValidPermutationTriple z)
    (hb : inputIsBalanced z) (s : ℕ) (index : SourceIndex (inputDimension z) s) :
    (sourceCenterCoefficientData z s index).Approximates
      (schubertCoords (inputPermutation 0 z h) (inputPermutation 1 z h)
        (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb))
      (schubertBranchMarker (inputPermutation 0 z h) (inputPermutation 1 z h)
        (inputPermutation 2 z h) ((inputIsBalanced_iff z h).mp hb))
      (fun k => (sourceCenter (inputDimension z) s index k : ℝ))
      (targetMesh (inputDimension z) s) := by
  simpa only [sourceCenterCoefficientData, sourceCenter, targetMesh_cast, targetPrecision] using
    cubeCenterCoefficientData_accurate z h hb (sourcePrecision (inputDimension z) s) index

end Sandwich
