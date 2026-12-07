import SchubertSandwich.PolynomialSystems.Relations
import Mathlib.Data.Finset.Max

/-! # The monomial columns of an affine resultant -/

namespace PolynomialSystems

open MvPolynomial

variable {K : Type*} {n : ℕ} [CommRing K]

/-- The degree of the homogeneous basis, or the truncation degree after dehomogenization. -/
def affineResultantDegree (n d : ℕ) : ℕ := n * (d - 1) + 1

/-- Coordinate indices at which a monomial admits the prescribed pure power as a factor. -/
def resultantExcessCoordinates (e : Fin n →₀ ℕ) (d : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => d ≤ e i

/-- A nonempty set of excess coordinates uses its least index. -/
def resultantPivot (e : Fin n →₀ ℕ) (d : ℕ) (h : (resultantExcessCoordinates e d).Nonempty) : Fin
  n :=
  (resultantExcessCoordinates e d).min' h

/-- The chosen pivot has exponent at least the equation degree bound. -/
theorem resultantPivot_degree {e : Fin n →₀ ℕ} {d : ℕ}
    (h : (resultantExcessCoordinates e d).Nonempty) : d ≤ e (resultantPivot e d h) :=
  (Finset.mem_filter.mp ((resultantExcessCoordinates e d).min'_mem h)).2

/-- The dehomogenized linear form with constant coordinate `none`. -/
noncomputable def resultantLinear (u : Option (Fin n) → K) : MvPolynomial (Fin n) K :=
  C (u none) + ∑ i, C (u (some i)) * X i

/-- The coefficient address reads the constant term or a linear coefficient. -/
theorem coeff_resultantLinear (u : Option (Fin n) → K) (e : Fin n →₀ ℕ) :
    (resultantLinear u).coeff e = (if 0 = e then u none else 0) +
      ∑ i, if Finsupp.single i 1 = e then u (some i) else 0 := by
  change (C (u none)).coeff e + (∑ i : Fin n, C (u (some i)) * X i).coeff e = _
  simp only [coeff_C, coeff_sum, coeff_C_mul, coeff_X, mul_ite, mul_one, mul_zero]

/-- The affine linear form has total degree at most one. -/
theorem resultantLinear_degree (u : Option (Fin n) → K) :
    (resultantLinear u).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  refine max_le (by simp) ((totalDegree_finsetSum _ _).trans (Finset.sup_le ?_))
  intro i _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  change (monomial (Finsupp.single i 1) (1 : K)).totalDegree ≤ 1
  have h := totalDegree_monomial_le (Finsupp.single i 1) (1 : K)
  rw [Finsupp.sum_single_index (by rfl)] at h
  exact h

/-- A relation column uses the least eligible equation, or the affine linear form when
all original exponents are below the degree bound. -/
noncomputable def affineResultantColumn (f : Fin n → MvPolynomial (Fin n) K) (d : ℕ)
    (u : Option (Fin n) → K) (e : TruncatedExponent (Fin n) (affineResultantDegree n d)) :
    MvPolynomial (Fin n) K :=
  if h : (resultantExcessCoordinates e.val d).Nonempty then
    let i := resultantPivot e.val d h
    monomial (e.val - Finsupp.single i d) 1 * f i
  else monomial e.val 1 * resultantLinear u

private theorem resultant_remove_add {e : Fin n →₀ ℕ} {d : ℕ}
    (h : (resultantExcessCoordinates e d).Nonempty) :
    e - Finsupp.single (resultantPivot e d h) d + Finsupp.single (resultantPivot e d h) d = e :=
  tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (resultantPivot_degree h))

private theorem resultant_remove_degree {e : Fin n →₀ ℕ} {d : ℕ}
    (h : (resultantExcessCoordinates e d).Nonempty) :
    (e - Finsupp.single (resultantPivot e d h) d).sum (fun _ a => a) + d = e.sum (fun _ a => a) :=
      by
  have he := congrArg (fun s : Fin n →₀ ℕ => s.sum fun _ a => a) (resultant_remove_add h)
  simpa [Finsupp.sum_add_index'] using he

/-- Every column lies in the stated degree truncation. -/
theorem affineResultantColumn_degree_le (f : Fin n → MvPolynomial (Fin n) K) (d : ℕ)
    (hf : ∀ i, (f i).totalDegree ≤ d) (u : Option (Fin n) → K)
    (e : TruncatedExponent (Fin n) (affineResultantDegree n d)) :
    (affineResultantColumn f d u e).totalDegree ≤ affineResultantDegree n d := by
  unfold affineResultantColumn
  split
  · rename_i hp
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add (totalDegree_monomial_le _ _)
      (hf _)).trans ((resultant_remove_degree hp).le.trans e.property))
  · rename_i hp
    have he (i : Fin n) : e.val i < d := by
      by_contra! hi
      exact hp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hsum := boundedExponent_sum_le (D := fun _ => d) ⟨e.val, he⟩
    have ht : e.val.sum (fun _ a => a) ≤ n * (d - 1) := by
      simpa [exponentBoxDegree, Nat.mul_comm] using hsum
    exact (totalDegree_mul _ _).trans (Nat.add_le_add
      ((totalDegree_monomial_le _ _).trans ht) (resultantLinear_degree u))

/-- For the separate pure powers and the homogenizing coordinate, each column is its
original basis monomial. -/
theorem affineResultantColumn_diagonal (d : ℕ)
    (e : TruncatedExponent (Fin n) (affineResultantDegree n d)) :
    affineResultantColumn (fun i => (X i : MvPolynomial (Fin n) K) ^ d) d
        (fun j => if j = none then 1 else 0) e = monomial e.val 1 := by
  unfold affineResultantColumn
  split
  · rename_i hp
    dsimp only
    rw [X_pow_eq_monomial, monomial_mul_monomial, resultant_remove_add hp, mul_one]
  · simp [resultantLinear]

/-- At a common affine zero of the equations and the linear form, all columns vanish. -/
theorem aeval_affineResultantColumn_eq_zero (f : Fin n → MvPolynomial (Fin n) K) (d : ℕ)
    (u : Option (Fin n) → K) (x : Fin n → K) (hf : ∀ i, aeval x (f i) = 0)
    (hu : aeval x (resultantLinear u) = 0)
    (e : TruncatedExponent (Fin n) (affineResultantDegree n d)) :
    aeval x (affineResultantColumn f d u e) = 0 := by
  unfold affineResultantColumn
  split
  · dsimp only
    rw [map_mul, hf, mul_zero]
  · rw [map_mul, hu, mul_zero]

/-- A coefficient homomorphism preserves each selected monomial column. -/
theorem map_affineResultantColumn {L : Type*} [CommRing L] (g : K →+* L)
    (f : Fin n → MvPolynomial (Fin n) K) (d : ℕ) (u : Option (Fin n) → K)
    (e : TruncatedExponent (Fin n) (affineResultantDegree n d)) :
    map g (affineResultantColumn f d u e) =
      affineResultantColumn (fun i => map g (f i)) d (fun i => g (u i)) e := by
  unfold affineResultantColumn
  by_cases h : (resultantExcessCoordinates e.val d).Nonempty
  · simp [h, map_monomial]
  · simp [h, resultantLinear, map_monomial]

end PolynomialSystems
