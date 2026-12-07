import SchubertSandwich.FlagVarieties.TypeA.Polynomials.DividedDifferenceCommutation
import Mathlib.GroupTheory.Perm.Sign

/-! # The adjacent divided-difference braid relation

The scaled three-letter operators both equal the six-term alternating
polynomial. Cancelling their common nonzero Vandermonde factor proves
the adjacent braid relation without localization.
-/

namespace Schubert

noncomputable section

open FinPermutation

variable {n : ℕ}

/-- Transpositions with consecutive adjacent supports satisfy the three-letter braid relation. -/
theorem adjacentTransposition_braid
    (a b : AdjacentPosition n) (hab : a.right = b.left) :
    (adjacentTransposition a : Fin n → Fin n) ∘
        adjacentTransposition b ∘ adjacentTransposition a =
      (adjacentTransposition b : Fin n → Fin n) ∘
        adjacentTransposition a ∘ adjacentTransposition b := by
  have hxy : a.left ≠ b.left := by
    rw [← hab]
    exact a.left_ne_right
  have hyz : b.left ≠ b.right := b.left_ne_right
  have hxz : a.left ≠ b.right :=
    (a.left_lt_right.trans (hab ▸ b.left_lt_right)).ne
  have hgroup : Equiv.swap a.left b.left * Equiv.swap b.left b.right *
      Equiv.swap a.left b.left =
      Equiv.swap b.left b.right * Equiv.swap a.left b.left *
        Equiv.swap b.left b.right := by
    calc
      Equiv.swap a.left b.left * Equiv.swap b.left b.right *
          Equiv.swap a.left b.left = Equiv.swap a.left b.right := by
        rw [Equiv.swap_comm a.left b.left,
          Equiv.swap_comm b.left b.right]
        exact Equiv.swap_mul_swap_mul_swap hyz.symm hxz.symm
      _ = Equiv.swap b.right a.left := Equiv.swap_comm _ _
      _ = Equiv.swap b.left b.right * Equiv.swap a.left b.left *
          Equiv.swap b.left b.right :=
        (Equiv.swap_mul_swap_mul_swap hxy hxz).symm
  funext k
  have hk := DFunLike.congr_fun hgroup k
  simpa only [Function.comp_apply, Equiv.Perm.mul_apply,
    adjacentTransposition, hab] using hk

/-- Adjacent variable swaps satisfy the type-A braid relation. -/
theorem adjacentVariableSwap_braid
    (a b : AdjacentPosition n) (hab : a.right = b.left)
    (p : BorelPresentation.PolynomialRing n) :
    adjacentVariableSwap a
        (adjacentVariableSwap b (adjacentVariableSwap a p)) =
      adjacentVariableSwap b
        (adjacentVariableSwap a (adjacentVariableSwap b p)) := by
  simp only [adjacentVariableSwap, MvPolynomial.renameEquiv_apply]
  simp_rw [MvPolynomial.rename_rename]
  congr 2
  exact adjacentTransposition_braid a b hab

private theorem left_braid_scaled
    (a b : AdjacentPosition n) (hab : a.right = b.left)
    (p : BorelPresentation.PolynomialRing n) :
    (adjacentRootPolynomial a * consecutiveLongRoot a b *
        adjacentRootPolynomial b) *
        adjacentDividedDifference a
          (adjacentDividedDifference b (adjacentDividedDifference a p)) =
      p - adjacentVariableSwap a p - adjacentVariableSwap b p +
        adjacentVariableSwap b (adjacentVariableSwap a p) +
        adjacentVariableSwap a (adjacentVariableSwap b p) -
        adjacentVariableSwap a
          (adjacentVariableSwap b (adjacentVariableSwap a p)) := by
  have hrootA (q : BorelPresentation.PolynomialRing n) :
      adjacentRootPolynomial a * adjacentDividedDifference a q =
        q - adjacentVariableSwap a q := by
    exact adjacentDividedDifference.root_mul a q
  have hrootB (q : BorelPresentation.PolynomialRing n) :
      adjacentRootPolynomial b * adjacentDividedDifference b q =
        q - adjacentVariableSwap b q := by
    exact adjacentDividedDifference.root_mul b q
  have hfirstSwap :
      adjacentVariableSwap a
          (consecutiveLongRoot a b *
            (adjacentRootPolynomial b *
              adjacentDividedDifference b (adjacentDividedDifference a p))) =
        consecutiveLongRoot a b *
          (adjacentRootPolynomial b *
            adjacentVariableSwap a
              (adjacentDividedDifference b (adjacentDividedDifference a p))) := by
    simp only [map_mul, swap_a_longRoot a b hab,
      swap_a_root_b a b hab]
    ring
  have hlongTimesSwap :
      consecutiveLongRoot a b *
          adjacentVariableSwap b (adjacentDividedDifference a p) =
        adjacentVariableSwap b
          (adjacentRootPolynomial a * adjacentDividedDifference a p) := by
    rw [map_mul, swap_b_root_a a b hab]
  have hmiddle :
      consecutiveLongRoot a b *
          (adjacentDividedDifference a p -
            adjacentVariableSwap b (adjacentDividedDifference a p)) =
        (p - adjacentVariableSwap a p) +
          adjacentRootPolynomial b * adjacentDividedDifference a p -
          adjacentVariableSwap b p +
          adjacentVariableSwap b (adjacentVariableSwap a p) := by
    calc
      consecutiveLongRoot a b *
          (adjacentDividedDifference a p -
            adjacentVariableSwap b (adjacentDividedDifference a p)) =
        (adjacentRootPolynomial a + adjacentRootPolynomial b) *
            adjacentDividedDifference a p -
          consecutiveLongRoot a b *
            adjacentVariableSwap b (adjacentDividedDifference a p) := by
              rw [adjacentRoot_add_eq_longRoot a b hab]
              ring
      _ = adjacentRootPolynomial a * adjacentDividedDifference a p +
          adjacentRootPolynomial b * adjacentDividedDifference a p -
          adjacentVariableSwap b
            (adjacentRootPolynomial a * adjacentDividedDifference a p) := by
              rw [hlongTimesSwap]
              ring
      _ = (p - adjacentVariableSwap a p) +
          adjacentRootPolynomial b * adjacentDividedDifference a p -
          adjacentVariableSwap b
            (p - adjacentVariableSwap a p) := by
              rw [hrootA p]
      _ = (p - adjacentVariableSwap a p) +
          adjacentRootPolynomial b * adjacentDividedDifference a p -
          adjacentVariableSwap b p +
          adjacentVariableSwap b (adjacentVariableSwap a p) := by
              rw [map_sub]
              ring
  have hmiddleSwap :
      adjacentVariableSwap a
        (consecutiveLongRoot a b *
          (adjacentDividedDifference a p -
            adjacentVariableSwap b (adjacentDividedDifference a p))) =
        adjacentRootPolynomial b * adjacentDividedDifference a p -
          adjacentVariableSwap a (adjacentVariableSwap b p) +
          adjacentVariableSwap a
            (adjacentVariableSwap b (adjacentVariableSwap a p)) := by
    rw [hmiddle]
    simp only [map_add, map_sub, map_mul,
      adjacentVariableSwap_involutive,
      adjacentDividedDifference.swap_left,
      swap_a_root_b a b hab]
    rw [← adjacentRoot_add_eq_longRoot a b hab, add_mul, hrootA p]
    ring
  calc
    (adjacentRootPolynomial a * consecutiveLongRoot a b *
        adjacentRootPolynomial b) *
        adjacentDividedDifference a
          (adjacentDividedDifference b (adjacentDividedDifference a p)) =
      consecutiveLongRoot a b * adjacentRootPolynomial b *
        (adjacentRootPolynomial a *
          adjacentDividedDifference a
            (adjacentDividedDifference b
              (adjacentDividedDifference a p))) := by ring
    _ = consecutiveLongRoot a b * adjacentRootPolynomial b *
        (adjacentDividedDifference b (adjacentDividedDifference a p) -
          adjacentVariableSwap a
            (adjacentDividedDifference b (adjacentDividedDifference a p))) := by
      rw [hrootA]
    _ = consecutiveLongRoot a b *
          (adjacentRootPolynomial b *
            adjacentDividedDifference b (adjacentDividedDifference a p)) -
        adjacentVariableSwap a
          (consecutiveLongRoot a b *
            (adjacentRootPolynomial b *
              adjacentDividedDifference b (adjacentDividedDifference a p))) := by
      rw [hfirstSwap]
      ring
    _ = consecutiveLongRoot a b *
          (adjacentDividedDifference a p -
            adjacentVariableSwap b (adjacentDividedDifference a p)) -
        adjacentVariableSwap a
          (consecutiveLongRoot a b *
            (adjacentDividedDifference a p -
              adjacentVariableSwap b (adjacentDividedDifference a p))) := by
      rw [hrootB]
    _ = p - adjacentVariableSwap a p - adjacentVariableSwap b p +
        adjacentVariableSwap b (adjacentVariableSwap a p) +
        adjacentVariableSwap a (adjacentVariableSwap b p) -
        adjacentVariableSwap a
          (adjacentVariableSwap b (adjacentVariableSwap a p)) := by
      rw [hmiddleSwap, hmiddle]
      ring

private theorem right_braid_scaled
    (a b : AdjacentPosition n) (hab : a.right = b.left)
    (p : BorelPresentation.PolynomialRing n) :
    (adjacentRootPolynomial a * consecutiveLongRoot a b *
        adjacentRootPolynomial b) *
        adjacentDividedDifference b
          (adjacentDividedDifference a (adjacentDividedDifference b p)) =
      p - adjacentVariableSwap b p - adjacentVariableSwap a p +
        adjacentVariableSwap a (adjacentVariableSwap b p) +
        adjacentVariableSwap b (adjacentVariableSwap a p) -
        adjacentVariableSwap b
          (adjacentVariableSwap a (adjacentVariableSwap b p)) := by
  have hrootA (q : BorelPresentation.PolynomialRing n) :
      adjacentRootPolynomial a * adjacentDividedDifference a q =
        q - adjacentVariableSwap a q := by
    exact adjacentDividedDifference.root_mul a q
  have hrootB (q : BorelPresentation.PolynomialRing n) :
      adjacentRootPolynomial b * adjacentDividedDifference b q =
        q - adjacentVariableSwap b q := by
    exact adjacentDividedDifference.root_mul b q
  have hfirstSwap :
      adjacentVariableSwap b
          (consecutiveLongRoot a b *
            (adjacentRootPolynomial a *
              adjacentDividedDifference a (adjacentDividedDifference b p))) =
        consecutiveLongRoot a b *
          (adjacentRootPolynomial a *
            adjacentVariableSwap b
              (adjacentDividedDifference a (adjacentDividedDifference b p))) := by
    simp only [map_mul, swap_b_longRoot a b hab,
      swap_b_root_a a b hab]
    ring
  have hlongTimesSwap :
      consecutiveLongRoot a b *
          adjacentVariableSwap a (adjacentDividedDifference b p) =
        adjacentVariableSwap a
          (adjacentRootPolynomial b * adjacentDividedDifference b p) := by
    rw [map_mul, swap_a_root_b a b hab]
  have hmiddle :
      consecutiveLongRoot a b *
          (adjacentDividedDifference b p -
            adjacentVariableSwap a (adjacentDividedDifference b p)) =
        (p - adjacentVariableSwap b p) +
          adjacentRootPolynomial a * adjacentDividedDifference b p -
          adjacentVariableSwap a p +
          adjacentVariableSwap a (adjacentVariableSwap b p) := by
    calc
      consecutiveLongRoot a b *
          (adjacentDividedDifference b p -
            adjacentVariableSwap a (adjacentDividedDifference b p)) =
        (adjacentRootPolynomial a + adjacentRootPolynomial b) *
            adjacentDividedDifference b p -
          consecutiveLongRoot a b *
            adjacentVariableSwap a (adjacentDividedDifference b p) := by
              rw [adjacentRoot_add_eq_longRoot a b hab]
              ring
      _ = adjacentRootPolynomial a * adjacentDividedDifference b p +
          adjacentRootPolynomial b * adjacentDividedDifference b p -
          adjacentVariableSwap a
            (adjacentRootPolynomial b * adjacentDividedDifference b p) := by
              rw [hlongTimesSwap]
              ring
      _ = adjacentRootPolynomial a * adjacentDividedDifference b p +
          (p - adjacentVariableSwap b p) -
          adjacentVariableSwap a
            (p - adjacentVariableSwap b p) := by
              rw [hrootB p]
      _ = (p - adjacentVariableSwap b p) +
          adjacentRootPolynomial a * adjacentDividedDifference b p -
          adjacentVariableSwap a p +
          adjacentVariableSwap a (adjacentVariableSwap b p) := by
              rw [map_sub]
              ring
  have hmiddleSwap :
      adjacentVariableSwap b
        (consecutiveLongRoot a b *
          (adjacentDividedDifference b p -
            adjacentVariableSwap a (adjacentDividedDifference b p))) =
        adjacentRootPolynomial a * adjacentDividedDifference b p -
          adjacentVariableSwap b (adjacentVariableSwap a p) +
          adjacentVariableSwap b
            (adjacentVariableSwap a (adjacentVariableSwap b p)) := by
    rw [hmiddle]
    simp only [map_add, map_sub, map_mul,
      adjacentVariableSwap_involutive,
      adjacentDividedDifference.swap_left,
      swap_b_root_a a b hab]
    rw [← adjacentRoot_add_eq_longRoot a b hab, add_mul, hrootB p]
    ring
  calc
    (adjacentRootPolynomial a * consecutiveLongRoot a b *
        adjacentRootPolynomial b) *
        adjacentDividedDifference b
          (adjacentDividedDifference a (adjacentDividedDifference b p)) =
      consecutiveLongRoot a b * adjacentRootPolynomial a *
        (adjacentRootPolynomial b *
          adjacentDividedDifference b
            (adjacentDividedDifference a
              (adjacentDividedDifference b p))) := by ring
    _ = consecutiveLongRoot a b * adjacentRootPolynomial a *
        (adjacentDividedDifference a (adjacentDividedDifference b p) -
          adjacentVariableSwap b
            (adjacentDividedDifference a (adjacentDividedDifference b p))) := by
      rw [hrootB]
    _ = consecutiveLongRoot a b *
          (adjacentRootPolynomial a *
            adjacentDividedDifference a (adjacentDividedDifference b p)) -
        adjacentVariableSwap b
          (consecutiveLongRoot a b *
            (adjacentRootPolynomial a *
              adjacentDividedDifference a (adjacentDividedDifference b p))) := by
      rw [hfirstSwap]
      ring
    _ = consecutiveLongRoot a b *
          (adjacentDividedDifference b p -
            adjacentVariableSwap a (adjacentDividedDifference b p)) -
        adjacentVariableSwap b
          (consecutiveLongRoot a b *
            (adjacentDividedDifference b p -
              adjacentVariableSwap a (adjacentDividedDifference b p))) := by
      rw [hrootA]
    _ = p - adjacentVariableSwap b p - adjacentVariableSwap a p +
        adjacentVariableSwap a (adjacentVariableSwap b p) +
        adjacentVariableSwap b (adjacentVariableSwap a p) -
        adjacentVariableSwap b
          (adjacentVariableSwap a (adjacentVariableSwap b p)) := by
      rw [hmiddleSwap, hmiddle]
      ring

/-- Type-A adjacent braid relation for the integral divided-difference
operators. -/
theorem adjacentDividedDifference_braid
    (a b : AdjacentPosition n) (hab : a.right = b.left)
    (p : BorelPresentation.PolynomialRing n) :
    adjacentDividedDifference a
        (adjacentDividedDifference b (adjacentDividedDifference a p)) =
      adjacentDividedDifference b
        (adjacentDividedDifference a (adjacentDividedDifference b p)) := by
  apply mul_left_cancel₀ (adjacentVandermonde_ne_zero a b hab)
  rw [left_braid_scaled a b hab p, right_braid_scaled a b hab p]
  rw [adjacentVariableSwap_braid a b hab p]
  ring

end

end Schubert
