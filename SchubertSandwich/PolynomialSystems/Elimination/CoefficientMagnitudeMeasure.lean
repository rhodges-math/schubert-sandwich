import SchubertSandwich.PolynomialSystems.Elimination.MagnitudeMeasure
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Basic

/-! # The sum of coefficient magnitudes bounds polynomial products -/

namespace PolynomialSystems

open AddMonoidAlgebra

variable {R Λ : Type*} [CommRing R] [AddCommMonoid Λ]

namespace MagnitudeMeasure

/-- Add all magnitudes in the finite coefficient support. -/
def algebraCoeffWeight (D : MagnitudeMeasure R) (p : AddMonoidAlgebra R Λ) : ℕ :=
  p.coeff.sum (fun _ r => D.weight r)

omit [AddCommMonoid Λ] in
/-- The weight of a single monomial is the weight of its coefficient. -/
theorem algebraCoeffWeight_single (D : MagnitudeMeasure R) (i : Λ) (r : R) :
    D.algebraCoeffWeight (single i r) = D.weight r := by
  unfold algebraCoeffWeight
  rw [coeff_single]
  exact Finsupp.sum_single_index (by exact D.weight_zero)

omit [AddCommMonoid Λ] in
private theorem algebraCoeffWeight_eq_sum_over (D : MagnitudeMeasure R) (p : AddMonoidAlgebra R Λ)
    (S : Finset Λ) (hS : p.coeff.support ⊆ S) :
    D.algebraCoeffWeight p = ∑ i ∈ S, D.weight (p.coeff i) := by
  unfold algebraCoeffWeight Finsupp.sum
  apply Finset.sum_subset hS
  intro i _ hi
  rw [Finsupp.notMem_support_iff.mp hi]
  exact D.weight_zero

private theorem algebraCoeffWeight_add (D : MagnitudeMeasure R) (a b : AddMonoidAlgebra R Λ) :
    D.algebraCoeffWeight (a + b) ≤ D.algebraCoeffWeight a + D.algebraCoeffWeight b := by
  classical
  let S := a.coeff.support ∪ b.coeff.support
  have hS : (a + b).coeff.support ⊆ S := Finsupp.support_add
  rw [D.algebraCoeffWeight_eq_sum_over _ S hS,
    D.algebraCoeffWeight_eq_sum_over _ S Finset.subset_union_left,
    D.algebraCoeffWeight_eq_sum_over _ S Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => D.weight_add (a.coeff i) (b.coeff i))

private theorem algebraCoeffWeight_sum_le {ι : Type*} (D : MagnitudeMeasure R)
    (s : Finset ι) (f : ι → AddMonoidAlgebra R Λ) :
    D.algebraCoeffWeight (∑ i ∈ s, f i) ≤ ∑ i ∈ s, D.algebraCoeffWeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; simp [algebraCoeffWeight]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (D.algebraCoeffWeight_add _ _).trans (Nat.add_le_add_left ih _)

private theorem algebraCoeffWeight_mul (D : MagnitudeMeasure R) (a b : AddMonoidAlgebra R Λ) :
    D.algebraCoeffWeight (a * b) ≤ D.algebraCoeffWeight a * D.algebraCoeffWeight b := by
  classical
  have hA : ∑ i ∈ a.coeff.support, single i (a.coeff i) = a := sum_coeff_single a
  have hB : ∑ j ∈ b.coeff.support, single j (b.coeff j) = b := sum_coeff_single b
  conv_lhs => rw [← hA, ← hB, Finset.sum_mul]; simp only [Finset.mul_sum]
  apply (D.algebraCoeffWeight_sum_le _ _).trans
  unfold algebraCoeffWeight Finsupp.sum
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply (D.algebraCoeffWeight_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [AddMonoidAlgebra.single_mul_single, D.algebraCoeffWeight_single]
  exact D.weight_mul _ _

/-- The sum of coefficient magnitudes is itself a magnitude measure. -/
def algebraCoefficients (D : MagnitudeMeasure R) (Λ : Type*) [AddCommMonoid Λ] :
    MagnitudeMeasure (AddMonoidAlgebra R Λ) where
  weight := D.algebraCoeffWeight
  weight_zero := by simp [algebraCoeffWeight]
  weight_one := by rw [AddMonoidAlgebra.one_def, D.algebraCoeffWeight_single, D.weight_one]
  weight_add := D.algebraCoeffWeight_add
  weight_mul := D.algebraCoeffWeight_mul
  weight_neg := fun f => by
    unfold algebraCoeffWeight Finsupp.sum
    simp only [AddMonoidAlgebra.coeff_neg, Finsupp.support_neg, Finsupp.neg_apply, D.weight_neg]

omit [AddCommMonoid Λ] in
/-- The weight of any coefficient is at most the total weight. -/
theorem algebraCoeff_weight_le (D : MagnitudeMeasure R) (p : AddMonoidAlgebra R Λ) (i : Λ) :
    D.weight (p.coeff i) ≤ D.algebraCoeffWeight p := by
  classical
  by_cases hi : i ∈ p.coeff.support
  · unfold algebraCoeffWeight Finsupp.sum
    exact Finset.single_le_sum (f := fun j => D.weight (p.coeff j)) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi, D.weight_zero]
    exact Nat.zero_le _

variable {S : Type*} [CommRing S]

/-- Transport a magnitude measure through a ring homomorphism. -/
def pullback (D : MagnitudeMeasure S) (f : R →+* S) : MagnitudeMeasure R where
  weight := D.weight ∘ f
  weight_zero := by simp only [Function.comp_apply, map_zero, D.weight_zero]
  weight_one := by simp only [Function.comp_apply, map_one, D.weight_one]
  weight_add := fun a b => by
    simpa only [Function.comp_apply, map_add] using D.weight_add (f a) (f b)
  weight_mul := fun a b => by
    simpa only [Function.comp_apply, map_mul] using D.weight_mul (f a) (f b)
  weight_neg := fun a => by simp only [Function.comp_apply, map_neg, D.weight_neg]

/-- Multivariate polynomial coefficients contribute their finite total magnitude. -/
noncomputable abbrev mvCoefficients (D : MagnitudeMeasure R) (σ : Type*) : MagnitudeMeasure
  (MvPolynomial σ R) :=
  D.algebraCoefficients (σ →₀ ℕ)

/-- Univariate polynomials use the same coefficient magnitude. -/
noncomputable abbrev polyCoefficients (D : MagnitudeMeasure R) : MagnitudeMeasure (Polynomial R) :=
  (D.algebraCoefficients ℕ).pullback (Polynomial.toFinsuppIso R).toRingHom

end MagnitudeMeasure

end PolynomialSystems
