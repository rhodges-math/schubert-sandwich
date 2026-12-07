import SchubertSandwich.PolynomialSystems.Elimination.ProjectionCandidates
import SchubertSandwich.PolynomialSystems.Elimination.ProjectiveLinear

/-! # A bounded candidate list for a separating projection -/

namespace PolynomialSystems

open MvPolynomial

variable {K : Type*} {n D : ℕ}

/-- The affine coordinates obtained by dividing by the projective chart coordinate. -/
def affineCoordinates [Div K] (v : Option (Fin n) → K) (j : Fin n) : K := v (some j) / v none

/-- The integer moment-curve directions used for choosing a linear projection. -/
def momentDirection [Semiring K] (a : ℕ) (j : Fin n) : K := (a : K) ^ j.val

variable [Field K]

/-- Evaluation of the projection polynomial is its moment-curve pairing. -/
theorem momentProjection_eval (a : ℕ) (x : Fin n → K) :
    (momentProjection x).eval (a : K) = ∑ j, x j * momentDirection a j := by
  simp only [momentProjection, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, momentDirection]

variable [CharZero K]

/-- Among the first `n D² + 1` natural moment-curve directions there is a direction
that avoids every point at infinity and separates every pair of distinct affine points. -/
theorem exists_separating_momentDirection (v : Fin D → Option (Fin n) → K) (hv : ∀ i, v i ≠ 0) :
    ∃ a ≤ n * D ^ 2,
      (∀ i, v i none = 0 → (∑ j, v i (some j) * momentDirection a j) ≠ 0) ∧
      (∀ i k, v i none ≠ 0 → v k none ≠ 0 →
        (∑ j, affineCoordinates (v i) j * momentDirection a j) =
          (∑ j, affineCoordinates (v k) j * momentDirection a j) →
        affineCoordinates (v i) = affineCoordinates (v k)) := by
  classical
  let obstruction : Fin D × Fin D → Fin n → K := fun p =>
    if p.1 = p.2 then (fun j => v p.1 (some j)) else affineCoordinates (v p.1) - affineCoordinates
      (v p.2)
  let S := {p : Fin D × Fin D // obstruction p ≠ 0}
  obtain ⟨a, ha, havoid⟩ := exists_nat_moment_separation
    (fun p : S => obstruction p.val) (fun p => p.property)
  have hcard : Fintype.card S ≤ D ^ 2 := by
    have h := Fintype.card_le_of_injective (Subtype.val : S → Fin D × Fin D) Subtype.val_injective
    simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using h
  refine ⟨a, ha.trans (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_right n hcard), ?_, ?_⟩
  · intro i hi
    have he : obstruction (i, i) = fun j => v i (some j) := by simp [obstruction]
    have hn : obstruction (i, i) ≠ 0 := by
      rw [he]
      intro h
      apply hv i
      funext j
      cases j with
      | none => exact hi
      | some j => exact congrFun h j
    have h := havoid ⟨(i, i), hn⟩
    rwa [momentProjection_eval, he] at h
  · intro i k _ _ he
    by_contra! hne
    have hik : i ≠ k := fun h => hne (congrArg (fun z => affineCoordinates (v z)) h)
    have h : obstruction (i, k) = affineCoordinates (v i) - affineCoordinates (v k) := by
      simp [obstruction, hik]
    have hn : obstruction (i, k) ≠ 0 := fun hz => hne (sub_eq_zero.mp (h.symm.trans hz))
    have hav := havoid ⟨(i, k), hn⟩
    rw [momentProjection_eval, h] at hav
    apply hav
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, he, sub_self]

end PolynomialSystems
