import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Card

/-! # Bounded integer choices for linear projections -/

namespace PolynomialSystems

open Polynomial

variable {K : Type*} [Field K]

/-- A family of univariate polynomials of degree at most `d` excludes at most `d` natural
values per polynomial. A range one longer than that bound contains a common nonroot. -/
theorem exists_nat_avoiding_polynomial_roots [CharZero K] {ι : Type*} [Fintype ι]
    (p : ι → K[X]) (d : ℕ)
    (hnonzero : ∀ i, p i ≠ 0) (hdegree : ∀ i, (p i).natDegree ≤ d) :
    ∃ a : ℕ, a ≤ Fintype.card ι * d ∧ ∀ i, (p i).eval (a : K) ≠ 0 := by
  classical
  let B := Fintype.card ι * d
  let roots := fun i => (p i).roots.toFinset
  let bad := Finset.univ.biUnion roots
  have hcard : bad.card ≤ B := by
    apply Finset.card_biUnion_le_card_mul
    intro i _
    exact ((Multiset.toFinset_card_le (p i).roots).trans (Polynomial.card_roots' (p i))).trans
      (hdegree i)
  let candidates := (Finset.range (B + 1)).image (fun a : ℕ => (a : K))
  have hcandidates : candidates.card = B + 1 := by
    dsimp only [candidates]
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hnot : ¬ candidates ⊆ bad := by
    intro hsub
    have hc := (Finset.card_le_card hsub).trans hcard
    rw [hcandidates] at hc
    exact Nat.not_succ_le_self B hc
  obtain ⟨a, ha, hab⟩ := Finset.not_subset.mp hnot
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
  refine ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), fun i hz => hab ?_⟩
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hnonzero i)).mpr hz)⟩

/-- Dot product with the moment curve, represented as a univariate polynomial. -/
noncomputable def momentProjection {n : ℕ} (point : Fin n → K) : K[X] :=
  ∑ j, C (point j) * X ^ j.val

/-- Every coordinate appears as the coefficient of its distinct power. -/
theorem momentProjection_coeff {n : ℕ} (point : Fin n → K) (j : Fin n) :
    (momentProjection point).coeff j.val = point j := by
  classical
  rw [momentProjection, finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    have hne : j.val ≠ i.val := fun he => hi (Fin.ext he.symm)
    simp [hne]
  · simp

/-- The parameter degree of the moment curve is at most the coordinate count. -/
theorem momentProjection_natDegree_le {n : ℕ} (point : Fin n → K) :
    (momentProjection point).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro m hm
  rw [momentProjection, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  have hne : m ≠ i.val := by have := i.isLt; omega
  simp [hne]

/-- A nonzero vector gives a nonzero projection polynomial. -/
theorem momentProjection_ne_zero {n : ℕ} {point : Fin n → K} (hp : point ≠ 0) :
    momentProjection point ≠ 0 := by
  intro he
  apply hp
  funext i
  rw [← momentProjection_coeff point i, he, coeff_zero]
  rfl

/-- The moments of finitely many nonzero vectors all admit a nonzero value at a common
natural parameter of explicitly bounded size. Apply this to points at infinity and to
the pairwise differences of affine points. -/
theorem exists_nat_moment_separation [CharZero K] {n : ℕ} {ι : Type*} [Fintype ι]
    (points : ι → (Fin n → K)) (hne : ∀ i, points i ≠ 0) :
    ∃ a : ℕ, a ≤ Fintype.card ι * n ∧ ∀ i, (momentProjection (points i)).eval (a : K) ≠ 0 :=
  exists_nat_avoiding_polynomial_roots (fun i => momentProjection (points i)) n
    (fun i => momentProjection_ne_zero (hne i)) (fun i => momentProjection_natDegree_le (points i))

end PolynomialSystems
