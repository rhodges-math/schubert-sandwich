import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.AddressRead
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.FlatAddresses
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.ProjectionWordAddresses

/-! # The shifted exponent and earlier coefficient of an outer equation -/

namespace PolynomialSystems

open MvPolynomial

variable {n b : ℕ}

/-- The spatial derivative adds one to a single exponent before reading the coefficient. -/
theorem shiftedSpatial_radix (B : ℕ) (e : Fin n →₀ ℕ) (j : Fin n) :
    radixExponent B (e + Finsupp.single j 1) = radixExponent B e + B ^ j.val := by
  rw [radixExponent_add, radixExponent_single, one_mul]

/-- A unit exponent shift preserves the radix digit bound when the shifted digit still fits. -/
theorem shiftedSpatial_digits {B : ℕ} (e : Fin n →₀ ℕ) (j : Fin n)
    (he : ∀ i, e i < B) (hj : e j + 1 < B) :
    ∀ i, (e + Finsupp.single j (1 : ℕ) : Fin n →₀ ℕ) i < B := by
  intro i
  by_cases h : i = j
  · subst i
    simpa only [Finsupp.add_apply, Finsupp.single_eq_same] using hj
  · simpa only [Finsupp.add_apply, Finsupp.single_eq_of_ne h, Nat.add_zero] using he i

/-- Exceeding the spatial radix degree makes the shifted coefficient zero. -/
theorem shiftedSpatial_coeff_eq_zero {K : Type*} [CommSemiring K] {B : ℕ}
    (p : MvPolynomial (Fin n) K) (hp : p.totalDegree < B)
    (e : Fin n →₀ ℕ) (j : Fin n) (hj : B ≤ e j + 1) :
    p.coeff (e + Finsupp.single j 1) = 0 := by
  by_contra h
  have he := mem_support_iff.mpr h
  have hdeg := le_totalDegree he
  let f := e + Finsupp.single j 1
  have hDigit : f j = e j + 1 := by
    simp only [f, Finsupp.add_apply, Finsupp.single_eq_same]
  have hle : f j ≤ p.totalDegree := truncatedExponent_coordinate_le ⟨f, hdeg⟩ j
  omega

/-- Every source address used by a surviving derivative coefficient is inside the original
prefix. -/
theorem priorStationarityAddress_lt {q B inner : ℕ} (hB : 1 < B)
    (hCap : B ^ (n + b + 1) ≤ 2 ^ q) (e : Fin n →₀ ℕ) (j : Fin n) (u : Fin b →₀ ℕ)
    (he : ∀ i, e i < B) (hj : e j + 1 < B) (hi : inner < B) (hu : ∀ i, u i < B) :
    inner + B * (radixExponent B e + B ^ j.val + B ^ n * radixExponent B u) < 2 ^ q := by
  rw [← shiftedSpatial_radix, ← stationarityFlatExponent_address]
  exact (radixExponent_lt hB _ (stationarityFlatExponent_digits (shiftedSpatial_digits e j he hj) hi
    hu)).trans_le hCap

/-- The linear-form segment of a parameter address stays inside its reserved slots. -/
theorem linearRadixWeight_lt {B : ℕ} (hB : 1 < B) (e : Option (Fin n) →₀ ℕ)
    (he : ∀ i, e i < B) : linearRadixWeight B e < B ^ (n + 1) := by
  let E := linearExponentAddresses (n := n) hB
  let i := E ⟨e, he⟩
  have h := linearRadixWeight_symm hB i
  change linearRadixWeight B (E.symm (E ⟨e, he⟩)).val = i.val at h
  rw [Equiv.symm_apply_apply] at h
  exact h.trans_lt i.isLt

/-- A zero low segment is exactly the zero linear-form exponent. -/
theorem linearRadixWeight_eq_zero {B : ℕ} (hB : 0 < B) (e : Option (Fin n) →₀ ℕ) :
    linearRadixWeight B e = 0 ↔ e = 0 := by
  constructor
  · intro h
    apply Finsupp.ext
    intro j
    let k := liftCoordinateEquiv n j
    have hTerm : e ((liftCoordinateEquiv n).symm k) * B ^ k.val ≤ linearRadixWeight B e := by
      unfold linearRadixWeight
      exact Finset.single_le_sum (f := fun i : Fin (n + 1) => e ((liftCoordinateEquiv n).symm
        i) * B ^ i.val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    rw [h, Nat.le_zero, show (liftCoordinateEquiv n).symm k = j from Equiv.symm_apply_apply
      _ _] at hTerm
    exact (Nat.mul_eq_zero.mp hTerm).resolve_right (Nat.ne_of_gt (Nat.pow_pos hB))
  · intro h
    subst e
    simp only [linearRadixWeight, Finsupp.zero_apply, zero_mul, Finset.sum_const_zero]

end PolynomialSystems
