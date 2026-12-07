import SchubertSandwich.Paper.RestrictedPathSimulation
import SchubertSandwich.SchubertIntersections.MonkPaths

/-! # Exact simulation of paths of permutation transpositions -/

noncomputable section

namespace Sandwich

open Encodings LinearProgramming Schubert Schubert.FinPermutation SchubertIntersections

/-- Serialize all values of the finite permutation in fixed-width words. -/
def pathPermutationWords {n : ℕ} (p : Equiv.Perm (Fin n)) : List Bool :=
  vecStr n (fun i => if hi : i < n then ((p ⟨i, hi⟩).val : ℤ) else 0) n

private theorem pathWordValue_permutation {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    pathWordValue n (pathPermutationWords p) i.val = (p i).val := by
  have hval : (p i).val < 2 ^ n := (p i).isLt.trans (Nat.lt_two_pow_self (n := n))
  rw [pathWordValue, pathPermutationWords, blockOf_vecStr i.isLt, dite_eq_left i.isLt,
    word_natCast, binValLE_toBitsLE, Nat.mod_eq_of_lt hval, min_eq_left (p i).isLt.le]

/-- A fixed-width permutation representation determines the whole permutation. -/
theorem pathPermutationWords_injective (n : ℕ) :
    Function.Injective (pathPermutationWords (n := n)) := by
  intro p q h
  apply Equiv.ext
  intro i
  apply Fin.ext
  rw [← pathWordValue_permutation p i, ← pathWordValue_permutation q i, h]

/-- Materializing a valid input component gives the corresponding permutation words. -/
theorem pathInputWords_of_valid (z : List Bool) (h : ValidPermutationTriple z) (word : Fin 3) :
    pathInputWords z word.val = pathPermutationWords (inputPermutation word z h) := by
  apply vecStr_congr
  intro i hi
  rw [dite_eq_left hi]
  rfl

private theorem transposedIndex_swap {n : ℕ} (p q i : Fin n) :
    transposedIndex p.val q.val i.val = (Equiv.swap p q i).val := by
  by_cases hp : i = p
  · subst i
    rw [transposedIndex, ite_eq_left rfl, Equiv.swap_apply_left]
  · by_cases hq : i = q
    · subst i
      rw [transposedIndex, ite_eq_right (fun h => hp (Fin.ext h)), ite_eq_left rfl,
        Equiv.swap_apply_right]
    · rw [transposedIndex, ite_eq_right (fun h => hp (Fin.ext h)),
        ite_eq_right (fun h => hq (Fin.ext h)), Equiv.swap_apply_of_ne_of_ne hp hq]

private theorem transposePathWords_permutation {n : ℕ} (x : Equiv.Perm (Fin n)) (p q : Fin n) :
    transposePathWords n p.val q.val (pathPermutationWords x) =
      pathPermutationWords (x * Equiv.swap p q) := by
  change ((List.range n).flatMap fun i =>
    blockOf n (pathPermutationWords x) (transposedIndex p.val q.val i)) =
      (List.range n).flatMap (fun i => word n
        (if hi : i < n then (((x * Equiv.swap p q) ⟨i, hi⟩).val : ℤ) else 0))
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  have hlt := List.mem_range.mp hi
  let position : Fin n := ⟨i, hlt⟩
  change blockOf n _ (transposedIndex p.val q.val position.val) = _
  rw [transposedIndex_swap p q position, pathPermutationWords,
    blockOf_vecStr (Equiv.swap p q position).isLt,
    dite_eq_left (Equiv.swap p q position).isLt, dite_eq_left hlt]
  rfl

/-- The fixed-word inversion count agrees with ordinary inversion length. -/
theorem pathInversionCount_of_permutation {n : ℕ} (p : Equiv.Perm (Fin n)) :
    pathInversionCount n (pathPermutationWords p) = length p := by
  rw [pathInversionCount, naturalInversionCount_eq_card]
  unfold length
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro ij _
  simp only [pathWordValue_permutation]
  rfl

/-- The decoded transpositions at the recorded cuts when their endpoints are in range. -/
def pathWitnessEdges {n m : ℕ} (witness : List Bool)
    (h : ∀ j : Fin m, pathEndpoint n witness j.val 0 < n ∧
      pathEndpoint n witness j.val 1 < n) (j : Fin m) : Fin n × Fin n :=
  (⟨pathEndpoint n witness j.val 0, (h j).1⟩, ⟨pathEndpoint n witness j.val 1, (h j).2⟩)

attribute [local irreducible] inputDimension inputPermutation pathPermutationWords

/-- The raw path simulation agrees with successive right multiplication by the decoded swaps. -/
theorem pathState_eq_monkPathVertex (z witness : List Bool) (hvalid : ValidPermutationTriple z)
    (h : ∀ j : Fin (inputDimension z - 1), pathEndpoint (inputDimension z) witness j.val 0 <
      inputDimension z ∧ pathEndpoint (inputDimension z) witness j.val 1 < inputDimension z)
    (rounds : ℕ) (hrounds : rounds ≤ inputDimension z - 1) :
    pathState z witness rounds =
      pathPermutationWords (monkPathVertex (inputPermutation 0 z hvalid)
        (pathWitnessEdges witness h) rounds) := by
  induction rounds with
  | zero =>
      rw [monkPathVertex_zero]
      exact pathInputWords_of_valid z hvalid 0
  | succ rounds ih =>
      let j : Fin (inputDimension z - 1) := ⟨rounds, by omega⟩
      have hstep : pathState z witness (rounds + 1) =
          transposePathWords (inputDimension z)
            (pathEndpoint (inputDimension z) witness rounds 0)
            (pathEndpoint (inputDimension z) witness rounds 1)
            (pathState z witness rounds) := rfl
      rw [hstep, ih (by omega), monkPathVertex_succ _ _ j]
      let e : Fin (inputDimension z) × Fin (inputDimension z) := pathWitnessEdges witness h j
      change transposePathWords (inputDimension z) e.1.val e.2.val
        (pathPermutationWords (monkPathVertex (inputPermutation 0 z hvalid)
          (pathWitnessEdges witness h) rounds)) = _
      exact transposePathWords_permutation _ e.1 e.2

end Sandwich
