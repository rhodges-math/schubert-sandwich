import SchubertSandwich.PolynomialSystems.Roadmaps.BivariateDegrees
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmDefinableStandardParts

/-! # Degree-preserving standard parts of bivariate equations -/

namespace RealAlgebraicSets

open Polynomial PolynomialSystems Finset

private noncomputable def bivariateFromArray {R : Type*} [Semiring R]
    (m n : ℕ) (coeff : ℕ → ℕ → R) : Polynomial (Polynomial R) :=
  ∑ j ∈ range (n + 1), monomial j (∑ i ∈ range (m + 1), monomial i (coeff i j))

private theorem coeff_coeff_bivariateFromArray {R : Type*} [Semiring R]
    (m n : ℕ) (f : ℕ → ℕ → R) (i j : ℕ) :
    ((bivariateFromArray m n f).coeff j).coeff i = if i ≤ m ∧ j ≤ n then f i j else 0 := by
  classical
  by_cases hi : i ≤ m <;> by_cases hj : j ≤ n <;>
    simp [bivariateFromArray, finsetSum_coeff, coeff_monomial, hi, hj]

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

/-- Normalize a nonzero bivariate polynomial by a largest coefficient.
The resulting standard-part equation is nonzero, preserves both
degree bounds, and holds at the standard parts of all bounded roots. -/
theorem exists_nonzero_standardPart_equation (hK : HasQuadraticFactors K)
    (p : Polynomial (Polynomial (InfinitesimalField K))) (hne : p ≠ 0) :
    ∃ q : Polynomial (Polynomial K), q ≠ 0 ∧ q.natDegree ≤ p.natDegree ∧
      (Bivariate.swap q).natDegree ≤ (Bivariate.swap p).natDegree ∧
      ∀ x y : boundedInfinitesimalSubring K, p.evalEval x.val y.val = 0 →
        q.evalEval (infinitesimalStandardPart hK x) (infinitesimalStandardPart hK y) = 0 := by
  classical
  let n := p.natDegree
  let m := (Bivariate.swap p).natDegree
  let box := (range (m + 1)) ×ˢ (range (n + 1))
  let weight (ij : ℕ × ℕ) := |(p.coeff ij.2).coeff ij.1|
  let weights := box.image weight
  have hweights : weights.Nonempty := by
    refine ⟨weight (0, 0), mem_image.mpr ⟨(0, 0), ?_, rfl⟩⟩
    simp [box]
  obtain ⟨⟨i, j⟩, hij, heq⟩ := mem_image.mp (weights.max'_mem hweights)
  have hi : i ≤ m := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hij).1)
  have hj : j ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hij).2)
  let pivot := (p.coeff j).coeff i
  have hcoef (j : ℕ) : (p.coeff j).natDegree ≤ m := (natDegree_bivariate_swap_le_iff p m).mp
    le_rfl j
  have hle (i' j' : ℕ) (hi' : i' ≤ m) (hj' : j' ≤ n) :
      |(p.coeff j').coeff i'| ≤ |pivot| := by
    change weight (i', j') ≤ weight (i, j)
    rw [heq]
    exact weights.le_max' _ (mem_image.mpr ⟨(i', j'), mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hi'), mem_range.mpr (Nat.lt_succ_of_le hj')⟩, rfl⟩)
  have hpivot : pivot ≠ 0 := by
    let t := (p.coeff n).natDegree
    have hcn : p.coeff n ≠ 0 := leadingCoeff_ne_zero.mpr hne
    have htt : (p.coeff n).coeff t ≠ 0 := leadingCoeff_ne_zero.mpr hcn
    have h := hle t n (hcoef n) le_rfl
    intro hz
    rw [hz, abs_zero] at h
    exact (not_le_of_gt (abs_pos.mpr htt)) h
  let f := infinitesimalFieldConstant K
  let scaled (i' j' : ℕ) := (p.coeff j').coeff i' / pivot
  have hzero (i' j' : ℕ) (h : ¬(i' ≤ m ∧ j' ≤ n)) : scaled i' j' = 0 := by
    dsimp only [scaled]
    by_cases hj' : j' ≤ n
    · have hi' : m < i' := lt_of_not_ge (fun hi' => h ⟨hi', hj'⟩)
      rw [coeff_eq_zero_of_natDegree_lt ((hcoef j').trans_lt hi'), zero_div]
    · rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < j' from lt_of_not_ge hj'), coeff_zero,
        zero_div]
  have hb (i' j' : ℕ) : scaled i' j' ∈ boundedInfinitesimalSubring K := by
    refine ⟨1, zero_lt_one, ?_⟩
    change |scaled i' j'| ≤ f 1
    rw [map_one]
    by_cases h : i' ≤ m ∧ j' ≤ n
    · rw [show scaled i' j' = (p.coeff j').coeff i' / pivot from rfl, abs_div]
      exact (div_le_one (abs_pos.mpr hpivot)).mpr (hle i' j' h.1 h.2)
    · rw [hzero i' j' h, abs_zero]
      exact zero_le_one
  let B := boundedInfinitesimalSubring K
  let P : Polynomial (Polynomial B) := bivariateFromArray m n (fun i j => ⟨scaled i j, hb i j⟩)
  let e : B →+* InfinitesimalField K := B.subtype
  let st : B →+* K := infinitesimalStandardPart hK
  let q := P.map (mapRingHom st)
  have hP : P.map (mapRingHom e) = C (C pivot⁻¹) * p := by
    apply Polynomial.ext
    intro j'
    apply Polynomial.ext
    intro i'
    rw [coeff_map, coe_mapRingHom, coeff_map, coeff_C_mul, coeff_C_mul]
    change e (((bivariateFromArray m n (fun i j => ⟨scaled i j, hb i j⟩)).coeff j').coeff i') = _
    rw [coeff_coeff_bivariateFromArray]
    by_cases h : i' ≤ m ∧ j' ≤ n
    · rw [ite_eq_left h]
      change (p.coeff j').coeff i' / pivot = pivot⁻¹ * (p.coeff j').coeff i'
      rw [div_eq_mul_inv, mul_comm]
    · rw [ite_eq_right h, map_zero]
      have hscaled := hzero i' j' h
      change (p.coeff j').coeff i' / pivot = 0 at hscaled
      rw [div_eq_mul_inv, mul_comm] at hscaled
      exact hscaled.symm
  have hqcoeff (i' j' : ℕ) :
      ((q.coeff j').coeff i') = if i' ≤ m ∧ j' ≤ n then st ⟨scaled i' j', hb i' j'⟩ else 0 := by
    dsimp only [q]
    rw [coeff_map, coe_mapRingHom, coeff_map]
    change st (((bivariateFromArray m n (fun i j => ⟨scaled i j, hb i j⟩)).coeff j').coeff i') = _
    rw [coeff_coeff_bivariateFromArray]
    split_ifs <;> simp
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · have hh : ((q.coeff j).coeff i) = 1 := by
      rw [hqcoeff, ite_eq_left ⟨hi, hj⟩]
      have h : (⟨scaled i j, hb i j⟩ : B) = 1 := Subtype.val_injective (div_self hpivot)
      rw [h, map_one]
    intro h
    rw [h, coeff_zero, coeff_zero] at hh
    exact zero_ne_one hh
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j' hj'
    ext i'
    rw [hqcoeff, ite_eq_right (fun h => (not_le_of_gt hj') h.2), coeff_zero]
  · apply (natDegree_bivariate_swap_le_iff q m).mpr
    intro j'
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i' hi'
    rw [hqcoeff, ite_eq_right (fun h => (not_le_of_gt hi') h.1)]
  · intro x y hz
    have hv := map_mapRingHom_evalEval e P x y
    rw [hP] at hv
    change (C (C pivot⁻¹) * p).evalEval x.val y.val = e (P.evalEval x y) at hv
    rw [evalEval_mul, hz, mul_zero] at hv
    have hPv : P.evalEval x y = 0 := Subtype.val_injective hv.symm
    change (P.map (mapRingHom st)).evalEval (st x) (st y) = 0
    rw [map_mapRingHom_evalEval, hPv, map_zero]

end RealAlgebraicSets
