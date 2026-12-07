import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.SquarefreeDivisor
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The monic squarefree input to the real-root recursion -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial Classical

/-- Normalize the squarefree quotient before approximating its distinct roots. -/
noncomputable def normalizedDeterminantSquarefree {K : Type*} [Field K] [DecidableEq K]
    (p : K[X]) : K[X] :=
  normalize (determinantSquarefreePart p)

/-- The monic squarefree quotient divides the original polynomial. -/
theorem monicDetSquarefree_monic_dvd {K : Type*} [Field K] [CharZero K]
    [DecidableEq K] {p : K[X]} (hp : p ≠ 0) :
    (normalizedDeterminantSquarefree p).Monic ∧ normalizedDeterminantSquarefree p ∣ p := by
  have hd := determinantSquarefreePart_dvd hp
  have hz : determinantSquarefreePart p ≠ 0 := fun h => hp (zero_dvd_iff.mp (h ▸ hd))
  exact ⟨monic_normalize hz, normalize_dvd_iff.mpr hd⟩

/-- Taking the normalized quotient removes multiplicities and keeps exactly
the same roots after an embedding. -/
theorem monicDetSquarefree_rootMultiplicity {K L : Type*} [Field K] [Field L]
    [CharZero K] [CharZero L] [DecidableEq K] [DecidableEq L] (f : K →+* L) {p : K[X]} (hp : p ≠ 0)
    (z : L) :
    ((normalizedDeterminantSquarefree p).map f).rootMultiplicity z =
      if (p.map f).IsRoot z then 1 else 0 := by
  unfold normalizedDeterminantSquarefree
  rw [← count_roots, Polynomial.map_normalize, roots_normalize, count_roots,
    determinantSquarefreePart_eq hp, neffSquarefreePart_rootMultiplicity_map f hp]
  split_ifs <;> rfl

/-- Membership in the distinct root set agrees over any extension field. -/
theorem normalizedDeterminantSquarefree_isRoot {K L : Type*} [Field K] [Field L]
    [CharZero K] [CharZero L] [DecidableEq K] [DecidableEq L] (f : K →+* L) {p : K[X]} (hp : p ≠ 0)
    (z : L) :
    ((normalizedDeterminantSquarefree p).map f).IsRoot z ↔ (p.map f).IsRoot z := by
  have hm := (monicDetSquarefree_monic_dvd hp).1.map f
  rw [← rootMultiplicity_pos hm.ne_zero, monicDetSquarefree_rootMultiplicity f hp]
  split
  next h => exact iff_of_true Nat.zero_lt_one h
  next h => exact iff_of_false (lt_irrefl 0) h

/-- The complexification of the normalized quotient is separable. -/
theorem monicDetSquarefree_complex_separable {K : Type*} [Field K] [CharZero K]
    [DecidableEq K] (f : K →+* ℂ) {p : K[X]} (hp : p ≠ 0) :
    ((normalizedDeterminantSquarefree p).map f).Separable := by
  let q := (normalizedDeterminantSquarefree p).map f
  have hm : q.Monic := (monicDetSquarefree_monic_dvd hp).1.map f
  apply (nodup_roots_iff_of_splits hm.ne_zero (IsAlgClosed.splits q)).mp
  rw [Multiset.nodup_iff_count_le_one]
  intro z
  rw [count_roots, monicDetSquarefree_rootMultiplicity f hp]
  split_ifs <;> omega

end PolynomialSystems
