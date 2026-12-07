import SchubertSandwich.SchubertIntersections.PluckerCoordinates
import SchubertSandwich.FlagVarieties.TypeA.Permutations.MonkCovers
import Mathlib.Order.Fin.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Fundamental-cut coordinates on elementary curves

The first k+1 columns define the coordinate for cut k. A transposition crossing
that cut has normalized Plücker value t, hence derivative one along its elementary curve.
-/

namespace SchubertIntersections

open Schubert.FinPermutation

open FlagVarieties Matrix

/-- The first k+1 column positions corresponding to the cut after zero-based position k. -/
def pluckerCutColumns {n : ℕ} (cut : Fin (n - 1)) : Fin (cut.val + 1) ↪o Fin n :=
  Fin.castLEOrderEmb (by have := cut.isLt; omega)

/-- The cut-column inclusion preserves each column's numerical position. -/
@[simp] theorem pluckerCutColumns_val {n : ℕ} (cut : Fin (n - 1)) (i : Fin (cut.val + 1)) :
    (pluckerCutColumns cut i).val = i.val := rfl

/-- A position belongs to the selected columns exactly when it is at or before the cut. -/
theorem mem_range_pluckerCutColumns {n : ℕ} (cut : Fin (n - 1)) (p : Fin n) :
    p ∈ Set.range (pluckerCutColumns cut) ↔ p.val ≤ cut.val := by
  constructor
  · rintro ⟨i, rfl⟩
    have := i.isLt
    simp only [pluckerCutColumns_val]
    omega
  · intro hp
    refine ⟨⟨p.val, by omega⟩, ?_⟩
    exact Fin.ext rfl

/-- The fundamental-cut coordinate of a crossing elementary curve is precisely its parameter. -/
theorem pluckerCutCoordinate_rootCurve {R : Type*} [CommRing R] {n : ℕ}
    (y : Equiv.Perm (Fin n)) (cut : Fin (n - 1)) (p q : Fin n)
    (hp : p.val ≤ cut.val) (hq : cut.val < q.val) (t : R) :
    pluckerCoordinate (y * Equiv.swap p q) (pluckerCutColumns cut)
      (pluckerRootCurve y p q t) = t := by
  let i : Fin (cut.val + 1) := ⟨p.val, by omega⟩
  have hi : pluckerCutColumns cut i = p := Fin.ext rfl
  have hq' : q ∉ Set.range (pluckerCutColumns cut) := by
    intro hmem
    have := (mem_range_pluckerCutColumns cut q).mp hmem
    omega
  simpa only [hi] using
    pluckerCoordinate_rootCurve_cross y (pluckerCutColumns cut) i q hq' t

/-- The selected coordinate has unit complex derivative along a crossing elementary curve. -/
theorem pluckerCutCoordinate_rootCurve_deriv {n : ℕ} (y : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n) (hp : p.val ≤ cut.val) (hq : cut.val < q.val)
    (z : ℂ) :
    HasDerivAt (fun t : ℂ => pluckerCoordinate (y * Equiv.swap p q) (pluckerCutColumns cut)
      (pluckerRootCurve y p q t)) 1 z := by
  have heq : (fun t : ℂ => pluckerCoordinate (y * Equiv.swap p q) (pluckerCutColumns cut)
      (pluckerRootCurve y p q t)) = (fun t : ℂ => t) :=
    funext (pluckerCutCoordinate_rootCurve y cut p q hp hq)
  rw [heq]
  exact hasDerivAt_id z

/-- An elementary curve through a permutation matrix is continuous in its scalar parameter. -/
theorem continuous_pluckerRootCurve {n : ℕ} (y : Equiv.Perm (Fin n)) (p q : Fin n) :
    Continuous (fun t : ℂ => pluckerRootCurve y p q t) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases hi : i = y q
  · subst i
    simp only [pluckerRootCurve, Matrix.transvection_mul_apply_same]
    fun_prop
  · simp only [pluckerRootCurve, Matrix.transvection_mul_apply_of_ne _ _ _ _ hi]
    exact continuous_const

end SchubertIntersections
