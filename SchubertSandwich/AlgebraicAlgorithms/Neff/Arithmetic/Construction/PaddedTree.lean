import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.RealRoots

/-! # Polynomially many positions for the parallel splitting tree -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

/-- Store a complete layer of a binary tree in child order. -/
def paddedBinaryLayer {A : Type*} (children : A → A × A) (root : A) : ℕ → List A
  | 0 => [root]
  | d + 1 => paddedBinaryLayer children (children root).1 d ++
      paddedBinaryLayer children (children root).2 d

/-- A full layer is obtained by expanding every previous slot simultaneously. -/
theorem paddedBinaryLayer_succ {A : Type*} (children : A → A × A) (root : A) (d : ℕ) :
    paddedBinaryLayer children root (d + 1) =
      (paddedBinaryLayer children root d).flatMap fun x => [(children x).1, (children x).2] := by
  induction d generalizing root with
  | zero => simp [paddedBinaryLayer]
  | succ d ih =>
    change paddedBinaryLayer children (children root).1 (d + 1) ++
      paddedBinaryLayer children (children root).2 (d + 1) =
      (paddedBinaryLayer children (children root).1 d ++
        paddedBinaryLayer children (children root).2 d).flatMap fun x => [(children x).1,
          (children x).2]
    rw [ih, ih, List.flatMap_append]

/-- The disjoint array has exactly its full allocated length. -/
theorem paddedBinaryLayer_length {A : Type*} (children : A → A × A) (root : A) (d : ℕ) :
    (paddedBinaryLayer children root d).length = 2 ^ d := by
  induction d generalizing root with
  | zero => rfl
  | succ d ih =>
    simp only [paddedBinaryLayer, List.length_append, ih, pow_succ, Nat.mul_two]

/-- A small-degree node persists as the left child, and an inactive identity
occupies its second slot. -/
noncomputable def neffPaddedChildren {K : Type*} [Field K]
    (split : K[X] → K[X] × K[X]) (p : K[X]) : K[X] × K[X] :=
  if p.natDegree ≤ 1 then (p, 1) else split p

/-- Only the linear node slots contribute their monic root. -/
noncomputable def neffLinearLeaf {K : Type*} [Field K] (p : K[X]) : Option K :=
  if p.natDegree = 1 then some (-p.coeff 0) else none

private theorem paddedBinaryLayer_small {K : Type*} [Field K]
    (split : K[X] → K[X] × K[X]) {p : K[X]} (h : p.natDegree ≤ 1) (d : ℕ) :
    ((paddedBinaryLayer (neffPaddedChildren split) p d).filterMap neffLinearLeaf) =
      (neffLinearLeaf p).toList := by
  induction d generalizing p with
  | zero => cases hp : neffLinearLeaf p <;> simp [paddedBinaryLayer, hp]
  | succ d ih =>
    have h1 : (1 : K[X]).natDegree ≤ 1 := by simp
    rw [paddedBinaryLayer, neffPaddedChildren, ite_eq_left h, List.filterMap_append,
      ih h, ih h1]
    simp [neffLinearLeaf]

/-- A full padded layer, followed by stable compaction, gives exactly the
original depth-first list of leaves. -/
theorem neffSplitLeaves_eq_padded {K : Type*} [Field K]
    (split : K[X] → K[X] × K[X]) (d : ℕ) (p : K[X]) :
    neffSplitLeaves split d p =
      (paddedBinaryLayer (neffPaddedChildren split) p d).filterMap neffLinearLeaf := by
  induction d generalizing p with
  | zero =>
    by_cases h : p.natDegree = 1 <;> simp [neffSplitLeaves, paddedBinaryLayer, neffLinearLeaf, h]
  | succ d ih =>
    by_cases hp : p.natDegree ≤ 1
    · rw [paddedBinaryLayer_small split hp]
      by_cases h1 : p.natDegree = 1
      · simp [h1, neffSplitLeaves, neffLinearLeaf]
      · have h0 : p.natDegree = 0 := by omega
        simp [h0, neffSplitLeaves, neffLinearLeaf]
    · have hn1 : p.natDegree ≠ 1 := by omega
      have hn0 : p.natDegree ≠ 0 := by omega
      simp only [neffSplitLeaves, hn1, hn0, ite_false, paddedBinaryLayer, neffPaddedChildren,
        ite_eq_right hp, List.filterMap_append]
      rw [ih, ih]

end PolynomialSystems
