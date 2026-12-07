import SchubertSandwich.Paper.RestrictedPathCorrectness

/-! # Compact fixed-width Monk path witnesses

The witness has two fields for each descent of the middle permutation, in increasing
order. The verifier inserts zero fields at the other cuts to run the existing simulator.
-/

noncomputable section

namespace Sandwich

open Complexity Encodings LinearProgramming
open scoped Classical

private def pathDescentsBefore (z : List Bool) (k : ℕ) : List ℕ :=
  (List.range k).filter fun i => decide (pathCutDescent z i)

/-- The number of descents strictly before a potential cut. -/
def pathDescentCount (z : List Bool) (k : ℕ) : ℕ := (pathDescentsBefore z k).length

private theorem pathDescentCount_unary {Z : List Bool → List Bool} {K : List Bool → ℕ}
    (hZ : Z ∈ FP) (hK : UnaryFn K) : UnaryFn (fun x => pathDescentCount (Z x) (K x)) := by
  have hpred := pathCutDescent_fpPred (mem_FP_comp pairFst_mem_FP hZ) UnaryFn.index
  refine (hK.count hpred).of_eq fun x => ?_
  have hl : ((pathDescentsBefore (Z x) (K x)).toFinset).card =
      (pathDescentsBefore (Z x) (K x)).length :=
    List.toFinset_card_of_nodup ((List.nodup_range).filter _)
  rw [pathDescentCount, ← hl]
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, pathDescentsBefore,
    List.mem_filter, List.mem_range, decide_eq_true_eq, Function.comp_apply, pairFst_pair,
    pairSnd_pair, List.length_replicate]

private theorem descentsBefore_eq_map {z : List Bool} (h : ValidPermutationTriple z)
    (cuts : List (Fin (inputDimension z - 1)))
    (hcuts : cuts.Pairwise (fun i j => i.val + 1 < j.val))
    (hv : inputPermutation 1 z h = (cuts.map simpleCutSwap).prod) :
    pathDescentsBefore z (inputDimension z - 1) = cuts.map Fin.val := by
  apply List.SortedLT.eq_of_mem_iff
    ((List.pairwise_lt_range.filter _).sortedLT)
    ((List.pairwise_map.mpr (hcuts.imp (fun hi => Nat.lt_of_succ_lt hi))).sortedLT)
  intro i
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨hi, hd⟩
    exact ⟨⟨i, hi⟩, (pathCutDescent_iff_mem h cuts hcuts hv ⟨i, hi⟩).mp hd, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.isLt, (pathCutDescent_iff_mem h cuts hcuts hv i).mpr hi⟩

private theorem descentsBefore_get {z : List Bool} {j : ℕ} (hd : pathCutDescent z j) :
    ∀ {k}, j < k →
      ∃ hi : pathDescentCount z j < (pathDescentsBefore z k).length,
        (pathDescentsBefore z k)[pathDescentCount z j] = j := by
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro hj
    have happ : pathDescentsBefore z (k + 1) =
        pathDescentsBefore z k ++ [k].filter (fun i => decide (pathCutDescent z i)) := by
      simp only [pathDescentsBefore, List.range_succ, List.filter_append]
    by_cases hlt : j < k
    · obtain ⟨hi, he⟩ := ih hlt
      have hlong : pathDescentCount z j < (pathDescentsBefore z (k + 1)).length := by
        rw [happ, List.length_append]
        omega
      refine ⟨hlong, ?_⟩
      simpa only [happ, List.getElem_append_left hi] using he
    · have hjk : j = k := by omega
      subst k
      have hfilter : [j].filter (fun i => decide (pathCutDescent z i)) = [j] := by
        apply List.filter_eq_self.mpr
        intro i hi
        obtain rfl := List.mem_singleton.mp hi
        exact decide_eq_true hd
      have hfull : pathDescentsBefore z (j + 1) = pathDescentsBefore z j ++ [j] := by
        rw [happ, hfilter]
      have hlong : pathDescentCount z j < (pathDescentsBefore z (j + 1)).length := by
        simp only [hfull, pathDescentCount, List.length_append, List.length_singleton]
        omega
      refine ⟨hlong, ?_⟩
      simp only [hfull, pathDescentCount, List.getElem_append_right (le_refl _),
        Nat.sub_self, List.getElem_cons_zero]

/-- The total number of descents equals the number of separated simple factors. -/
theorem pathDescentCount_full {z : List Bool} (h : ValidPermutationTriple z)
    (cuts : List (Fin (inputDimension z - 1)))
    (hcuts : cuts.Pairwise (fun i j => i.val + 1 < j.val))
    (hv : inputPermutation 1 z h = (cuts.map simpleCutSwap).prod) :
    pathDescentCount z (inputDimension z - 1) = cuts.length := by
  rw [pathDescentCount, descentsBefore_eq_map h cuts hcuts hv, List.length_map]

/-- The index of a cut in the increasing list of descents counts the earlier descents. -/
theorem pathDescentCount_get {z : List Bool} (h : ValidPermutationTriple z)
    (cuts : List (Fin (inputDimension z - 1)))
    (hcuts : cuts.Pairwise (fun i j => i.val + 1 < j.val))
    (hv : inputPermutation 1 z h = (cuts.map simpleCutSwap).prod) (i : Fin cuts.length) :
    pathDescentCount z (cuts.get i).val = i.val := by
  have hd := (pathCutDescent_iff_mem h cuts hcuts hv (cuts.get i)).mpr (cuts.get_mem i)
  obtain ⟨hi, he⟩ := descentsBefore_get hd (cuts.get i).isLt
  let xs := pathDescentsBefore z (inputDimension z - 1)
  have hi' : i.val < xs.length := by
    rw [show xs = cuts.map Fin.val from descentsBefore_eq_map h cuts hcuts hv, List.length_map]
    exact i.isLt
  have hget : xs[i.val] = (cuts.get i).val := by
    simp only [xs, descentsBefore_eq_map h cuts hcuts hv, List.getElem_map, List.get_eq_getElem]
  have hnodup : xs.Nodup := (List.nodup_range).filter _
  exact hnodup.getElem_inj.mp (he.trans hget.symm)

/-- The exact number of bits for the two width-rank fields at every active cut. -/
def compactPathWitnessLength (z : List Bool) : ℕ :=
  2 * pathDescentCount z (inputDimension z - 1) * inputDimension z

/-- The compact witness length is polynomial-time in unary. -/
theorem compactPathLength_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn (fun x => compactPathWitnessLength (Z x)) :=
  let hN := inputDimension_unary hZ
  ((UnaryFn.const 2).mul (pathDescentCount_unary hZ (hN.sub (UnaryFn.const 1)))).mul hN

private def paddedField (z witness : List Bool) (field : ℕ) : List Bool :=
  let cut := field / 2
  let n := inputDimension z
  if pathCutDescent z cut then
    blockOf n witness (2 * pathDescentCount z cut + field % 2)
  else List.replicate n false

private theorem length_paddedField (z witness : List Bool) (field : ℕ) :
    (paddedField z witness field).length = inputDimension z := by
  dsimp only [paddedField]
  split <;> simp only [length_blockOf, List.length_replicate]

/-- Place the compact witness fields at the descent cuts, adding zero idle fields. -/
def expandPathWitness (z witness : List Bool) : List Bool :=
  (List.range (2 * (inputDimension z - 1))).flatMap (paddedField z witness)

/-- Inserting idle fields has deterministic polynomial bit complexity. -/
theorem expandPathWitness_mem_FP {Z B : List Bool → List Bool} (hZ : Z ∈ FP) (hB : B ∈ FP) :
    (fun x => expandPathWitness (Z x) (B x)) ∈ FP := by
  have hN := inputDimension_unary hZ
  apply flatMap_range_mem_FP'
    ((UnaryFn.const 2).mul (hN.sub (UnaryFn.const 1)))
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hN' := hN.comp pairFst_mem_FP
  have hk := UnaryFn.index.div (UnaryFn.const 2)
  have hf := (UnaryFn.const 2).mul (pathDescentCount_unary hZ' hk)
  have hi := hf.add (UnaryFn.index.mod (UnaryFn.const 2))
  exact FPPred.ite_mem_FP (pathCutDescent_fpPred hZ' hk)
    (blockOf_mem_FP hN' (mem_FP_comp pairFst_mem_FP hB) hi) (hN'.replicate_mem_FP false)

/-- Padding creates precisely the full verifier's two fields per potential cut. -/
theorem length_expandPathWitness (z witness : List Bool) :
    (expandPathWitness z witness).length = pathWitnessLength z :=
  length_flatMap_range_const _ _ _ (length_paddedField z witness)

private theorem blockOf_expandPathWitness {z witness : List Bool} {j offset : ℕ}
    (hj : j < inputDimension z - 1) (hoffset : offset < 2) :
    blockOf (inputDimension z) (expandPathWitness z witness) (2 * j + offset) =
      if pathCutDescent z j then
        blockOf (inputDimension z) witness (2 * pathDescentCount z j + offset)
      else List.replicate (inputDimension z) false := by
  rw [expandPathWitness, blockOf_flatMap (length_paddedField z witness) _ _ (by omega)]
  have hdiv : (2 * j + offset) / 2 = j := by omega
  have hmod : (2 * j + offset) % 2 = offset := by omega
  simp only [paddedField, hdiv, hmod]

/-- Each active endpoint reads the corresponding compact field. -/
theorem pathEndpoint_expand_active {z witness : List Bool} {j offset : ℕ}
    (hj : j < inputDimension z - 1) (hoffset : offset < 2) (hd : pathCutDescent z j) :
    pathEndpoint (inputDimension z) (expandPathWitness z witness) j offset =
      pathEndpoint (inputDimension z) witness (pathDescentCount z j) offset := by
  simp only [pathEndpoint, fixedFieldValue, blockOf_expandPathWitness hj hoffset, ite_eq_left hd]

/-- Each inactive endpoint is zero in the padded representation. -/
theorem pathEndpoint_expand_inactive {z witness : List Bool} {j offset : ℕ}
    (hj : j < inputDimension z - 1) (hoffset : offset < 2) (hd : ¬pathCutDescent z j) :
    pathEndpoint (inputDimension z) (expandPathWitness z witness) j offset = 0 := by
  simp only [pathEndpoint, fixedFieldValue, blockOf_expandPathWitness hj hoffset, ite_eq_right hd,
    binValLE_replicate_false, Nat.zero_min]

end Sandwich
