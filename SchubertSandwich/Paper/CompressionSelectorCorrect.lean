import SchubertSandwich.Paper.CompressionSelectorRelations

/-! # The deterministic row and sign qualify at every discrepancy

The first qualifying action gives the narrow signed slab. The wide case selects the same
unique maximal inverse row as geometric coverage, and the bad case uses row zero and false.
-/

noncomputable section

namespace Sandwich

open CubeCovers CompactIncidence Complexity LinearProgramming Matrix Encodings

private theorem large_sign_irrel {n s : ℕ} (data : RationalAffineData (coordinateDimension n))
    (t : Fin (coordinateDimension n) → ℚ) (row pivot : Fin (coordinateDimension n))
    (a b : Bool) (hg : data.RationalGood (targetMesh n s) (coverBound n) (sourceMesh n s))
    (hs : ¬data.inverseNorm ^ 2 * sourceMesh n s ≤ 1)
    (hcert : CompressionCoverageCertificate n s data t row a pivot) :
    CompressionCoverageCertificate n s data t row b pivot := by
  have hslab : compressionCoverageSlab n s data row b pivot =
      compressionCoverageSlab n s data row a pivot := by
    dsimp only [compressionCoverageSlab, discrepancySlabAt]
    simp only [ite_eq_left hg, ite_eq_right hs]
  exact ⟨by rw [hslab]; exact hcert.first,
    by rw [hslab]; exact hcert.nonzero,
    by rw [hslab]; exact hcert.ordered,
    by rw [hslab]; exact hcert.member,
    by rw [hslab]; exact hcert.radius,
    by rw [hslab]; exact hcert.width⟩

attribute [local irreducible] inputRank inputDimension rawCoefficientMatrix rawCoefficientValue
  rawTargetNumerator compressionSelectorAction compressionSelectorCutoff

variable (z : List Bool)

local notation "n" => inputRank (verifierData z)
local notation "s" => inputAccuracy (verifierData z)
local notation "d" => coordinateDimension n
local notation "D" => (predicateDenominator n s : ℤ)
local notation "B" => rawCoefficientMatrix z
local notation "data" => rawCoefficientData z
local notation "point" => targetCenter n s (targetIndexOfBits n s (verifierSeed z))

private theorem signed_value (hdet : (Matrix.of fun i j : Fin d => B i j).det ≠ 0)
    (i : Fin d) (negative : Bool) :
    DiscrepancySlab.signedInverseRow data i negative ⬝ᵥ (point - (data).value) =
      ((if negative then -compressionSelectorAction z i
        else compressionSelectorAction z i : ℤ) : ℚ) /
        ((safeInverseDen B d : ℚ) * D) := by
  have ha := compressionSelectorAction_eq z hdet i
  change rationalMatrixInverse (data).linear i ⬝ᵥ (point - (data).value) = _ at ha
  cases negative
  · simpa only [DiscrepancySlab.signedInverseRow, Bool.false_eq_true, ite_false] using ha
  · simpa only [DiscrepancySlab.signedInverseRow, ite_true, Pi.neg_apply, dotProduct,
      neg_mul, Finset.sum_neg_distrib, Int.cast_neg, neg_div] using congrArg Neg.neg ha

private theorem signed_cutoff_iff (hn : 0 < n)
    (hdet : (Matrix.of fun i j : Fin d => B i j).det ≠ 0) (i : Fin d) (negative : Bool) :
    DiscrepancySlab.goodCutoff data (sourceMesh n s)
        ((coverBound n : ℚ) * sourceMesh n s ^ 2 / 4) ≤
      DiscrepancySlab.signedInverseRow data i negative ⬝ᵥ (point - (data).value) ↔
    compressionSelectorCutoff z ≤
      (if negative then -compressionSelectorAction z i else compressionSelectorAction z i) := by
  have hD : (0 : ℚ) < D := by exact_mod_cast predicateDenominator_pos n s
  have hden : (0 : ℚ) < safeInverseDen B d := by exact_mod_cast safeInverseDen_pos B d
  have hscale := mul_pos hden hD
  rw [signed_value z hdet i negative, le_div_iff₀ hscale]
  have hc := compressionSelectorCutoff_eq z hn hdet
  rw [mul_comm _ ((safeInverseDen B d : ℚ) * D), ← hc]
  exact_mod_cast Iff.rfl

private theorem large_first (hn : 0 < n) (htag : compressionSelectorTag z = 2)
    (hdet : (Matrix.of fun i j : Fin d => B i j).det ≠ 0)
    (hi : compressionSelectorRow z < d) :
    IsFirstAbsMax (fun j => ∑ k, |rationalMatrixInverse (data).linear j k|)
      ⟨compressionSelectorRow z, hi⟩ := by
  have hd : 0 < d := coordinateDimension_pos hn
  have heq := compressionSelectorRow_of_large z htag
  have hnonneg (i : ℕ) : 0 ≤ safeInverseRowSum B d D i := by
    unfold safeInverseRowSum
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hfirst : IsFirstAbsMax (fun i : Fin d => safeInverseRowSum B d D i)
      ⟨compressionSelectorRow z, hi⟩ := by
    refine ⟨?_, ?_⟩
    · intro i
      change |safeInverseRowSum B d D i| ≤ |safeInverseRowSum B d D (compressionSelectorRow z)|
      rw [heq, abs_of_nonneg (hnonneg i), abs_of_nonneg (hnonneg _)]
      exact le_argmaxIdx (safeInverseRowSum B d D) i.isLt
    · intro k hk
      change compressionSelectorRow z ≤ k.val
      rw [heq]
      by_contra hlt
      have hlt' : k.val < argmaxIdx (safeInverseRowSum B d D) d := by omega
      apply not_of_lt_firstIdx hlt'
      intro i hi'
      have hh := hk ⟨i, hi'⟩
      simpa only [abs_of_nonneg (hnonneg _)] using hh
  have hD : D ≠ 0 := by exact_mod_cast (predicateDenominator_pos n s).ne'
  have hden : (0 : ℚ) < safeInverseDen B d := by exact_mod_cast safeInverseDen_pos B d
  apply (compressionSlab_firstAbsMax_iff _ _ (safeInverseDen B d) hden ?_ _).mp hfirst
  intro i
  have hr := rationalAffine_inverse_rows data B D hD (fun _ _ => rfl) hdet i
  rw [safeInverseRowSum_of_regular B d D i hdet, safeInverseDen_of_regular B d hdet]
  rw [hr]
  have hden0 : (inverseDen B d : ℚ) ≠ 0 := by
    exact_mod_cast ((inverseDen_pos_iff B d).mpr hdet).ne'
  field_simp

/-- Every discrepancy has an in-range deterministic selector and coverage certificate. -/
theorem compressionSelector_qualifies (hz : ValidVerifier z) (hy : NontrivialCode (verifierData z))
    (hupper : rawUpper z = true) (hlower : rawLower z = false) :
    ∃ hi : compressionSelectorRow z < d, ∃ pivot : Fin d,
      CompressionCoverageCertificate n s data point ⟨compressionSelectorRow z, hi⟩
        (compressionSelectorNegative z) pivot := by
  classical
  have hn : 0 < n := by have := hy.2; omega
  have hd : 0 < d := coordinateDimension_pos hn
  obtain ⟨row0, negative0, pivot0, hcert0, hcut0, hmax0, hbad0⟩ :=
    exists_raw_discrepancy_coverage z hz hy hupper hlower
  by_cases ht0 : compressionSelectorTag z = 0
  · have hbad := (compressionSelectorTag_zero_iff z).mp ht0
    obtain ⟨hr0, hb0⟩ := hbad0 hbad
    have hr := compressionSelectorRow_of_bad z ht0
    have hneg := compressionSelectorNegative_of_not_small z (by omega)
    have hi : compressionSelectorRow z < d := by rw [hr]; exact hd
    have heq : (⟨compressionSelectorRow z, hi⟩ : Fin d) = row0 := by
      apply Fin.ext
      change compressionSelectorRow z = row0.val
      rw [hr, hr0]
    refine ⟨hi, pivot0, ?_⟩
    simpa only [heq, hneg, hb0] using hcert0
  · by_cases ht2 : compressionSelectorTag z = 2
    · have hg := (compressionSelectorTag_two_iff z hn).mp ht2
      have hdet := ((compressionSelectorGood_iff z).mp hg.1).1
      have hr := compressionSelectorRow_of_large z ht2
      have hi : compressionSelectorRow z < d := by rw [hr]; exact argmaxIdx_lt _ hd
      have hfirst := large_first z hn ht2 hdet hi
      have hold := hmax0 hg.1 hg.2
      have heq : (⟨compressionSelectorRow z, hi⟩ : Fin d) = row0 :=
        le_antisymm (hfirst.2 _ hold.1) (hold.2 _ hfirst.1)
      have hneg := compressionSelectorNegative_of_not_small z (by omega)
      refine ⟨hi, pivot0, ?_⟩
      rw [heq, hneg]
      exact large_sign_irrel data point row0 pivot0 negative0 false hg.1 hg.2 hcert0
    · have ht1 : compressionSelectorTag z = 1 := by
        have := compressionSelectorTag_le_two z
        omega
      have hg := (compressionSelectorTag_one_iff z hn).mp ht1
      have hdet := ((compressionSelectorGood_iff z).mp hg.1).1
      have hcutOld := (signed_cutoff_iff z hn hdet row0 negative0).mp (hcut0 hg.1 hg.2)
      have habsOld : (if negative0 then -compressionSelectorAction z row0
          else compressionSelectorAction z row0) ≤ |compressionSelectorAction z row0| := by
        cases negative0
        · exact le_abs_self _
        · exact neg_le_abs _
      have hex : ∃ i < d, compressionSelectorCutoff z ≤ |compressionSelectorAction z i| :=
        ⟨row0, row0.isLt, hcutOld.trans habsOld⟩
      obtain ⟨hi, hqual⟩ := compressionSelectorRow_small_spec z ht1 hex
      let row : Fin d := ⟨compressionSelectorRow z, hi⟩
      have hcutInt : compressionSelectorCutoff z ≤
          (if compressionSelectorNegative z then -compressionSelectorAction z row
            else compressionSelectorAction z row) := by
        rw [compressionSelector_signed_eq_abs z ht1]
        exact hqual
      have hcut := (signed_cutoff_iff z hn hdet row (compressionSelectorNegative z)).mpr hcutInt
      obtain ⟨pivot, hp, _⟩ := exists_unique_firstAbsMax hd
        (DiscrepancySlab.signedInverseRow data row (compressionSelectorNegative z))
      have houter := (raw_discrepancy_geometry z hz hy hupper hlower).1
      exact ⟨hi, pivot, goodSmall_compressionCoverage data point
        ((cubeGood_iff_rationalGood n s data).mpr hg.1) hg.2
        (rawCoefficientData_rowSumMax_le z hy) houter row
        (compressionSelectorNegative z) pivot hp hcut⟩

end Sandwich
