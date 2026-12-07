import SchubertSandwich.PolynomialSystems.Elimination.StationarityPolynomial

/-! # Degree estimates preserved by finite polynomial arithmetic -/

namespace PolynomialSystems

/-- An upper degree with the usual bounds for sums and products. -/
structure DegreeMeasure (R : Type*) [CommRing R] where
  /-- The degree bound assigned to each element. -/
  degree : R → ℕ
  degree_zero : degree 0 = 0
  degree_one : degree 1 = 0
  degree_add : ∀ x y, degree (x + y) ≤ max (degree x) (degree y)
  degree_mul : ∀ x y, degree (x * y) ≤ degree x + degree y
  degree_neg : ∀ x, degree (-x) = degree x

namespace DegreeMeasure

variable {R : Type*} [CommRing R] (D : DegreeMeasure R)

/-- Natural constants have degree zero. -/
theorem degree_natCast (k : ℕ) : D.degree (k : R) = 0 := by
  induction k with
  | zero => simpa only [Nat.cast_zero] using D.degree_zero
  | succ k ih =>
    rw [Nat.cast_succ]
    exact Nat.eq_zero_of_le_zero ((D.degree_add _ _).trans (by rw [ih, D.degree_one, max_self]))

/-- Subtraction preserves the larger degree bound. -/
theorem degree_sub (x y : R) : D.degree (x - y) ≤ max (D.degree x) (D.degree y) := by
  rw [sub_eq_add_neg, ← D.degree_neg y]
  simpa only [D.degree_neg] using D.degree_add x (-y)

/-- Taking a power multiplies the degree bound by the exponent. -/
theorem degree_pow (x : R) (k : ℕ) : D.degree (x ^ k) ≤ k * D.degree x := by
  induction k with
  | zero => simp only [pow_zero, D.degree_one, Nat.zero_mul, le_refl]
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (D.degree_mul _ _).trans (Nat.add_le_add_right ih _)

/-- A common degree bound for summands also bounds their sum. -/
theorem degree_sum_le {ι : Type*} (S : Finset ι) (f : ι → R) (b : ℕ)
    (h : ∀ i ∈ S, D.degree (f i) ≤ b) : D.degree (∑ i ∈ S, f i) ≤ b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, D.degree_zero, Nat.zero_le]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (D.degree_add _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- The degree of a finite product is bounded by the sum of the degree bounds. -/
theorem degree_prod_le {ι : Type*} (S : Finset ι) (f : ι → R) (b : ι → ℕ)
    (h : ∀ i ∈ S, D.degree (f i) ≤ b i) : D.degree (∏ i ∈ S, f i) ≤ ∑ i ∈ S, b i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, D.degree_one, le_refl]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (D.degree_mul _ _).trans (Nat.add_le_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- The determinant adds at most one entry degree per column. -/
theorem degree_det_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (b : ℕ) (hA : ∀ i j, D.degree (A i j) ≤ b) :
    D.degree A.det ≤ Fintype.card ι * b := by
  rw [Matrix.det_apply]
  apply D.degree_sum_le
  intro π _
  have h := D.degree_prod_le Finset.univ (fun i => A (π i) i) (fun _ => b) (fun i _ => hA _ _)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at h
  have hz : D.degree ((Equiv.Perm.sign π : ℤ) : R) = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with he | he
    · simp only [he, Units.val_one, Int.cast_one, D.degree_one]
    · simp only [he, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, D.degree_neg,
      D.degree_one]
  change D.degree ((Equiv.Perm.sign π : ℤ) • ∏ i, A (π i) i) ≤ _
  rw [zsmul_eq_mul]
  exact (D.degree_mul _ _).trans (by rw [hz, Nat.zero_add]; exact h)

end DegreeMeasure

/-- Total degree in a chosen family of variables is a degree measure. -/
def mvTotalDegreeMeasure (σ R : Type*) [CommRing R] : DegreeMeasure (MvPolynomial σ R) where
  degree := MvPolynomial.totalDegree
  degree_zero := MvPolynomial.totalDegree_zero
  degree_one := MvPolynomial.totalDegree_one
  degree_add := MvPolynomial.totalDegree_add
  degree_mul := MvPolynomial.totalDegree_mul
  degree_neg := MvPolynomial.totalDegree_neg

end PolynomialSystems
