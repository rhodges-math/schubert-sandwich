import SchubertSandwich.RangeAvoidance.UniformTreePathCore

/-!
# Uniform polynomial-time tree descent

Tree labels are computed by repeatedly evaluating the iterated map and selecting the addressed
child block. The state keeps the fixed input and word width while consuming the remaining path.
-/

namespace RangeAvoidance

open Complexity
open LinearProgramming

/-- The exact-width root word read from the uniform traversal input. -/
def uniformTreeRoot (m : List Bool → ℕ) (code : List Bool) :
    List.Vector Bool (m (pairFst code)) :=
  ⟨fitTo (m (pairFst code)) (pairFst (pairSnd code)), length_fitTo _ _⟩

/-- Normalize the root word while retaining the input parameter and descent path. -/
def uniformTreeInitial (m : List Bool → ℕ) (code : List Bool) : List Bool :=
  pair (pairFst code) (pair (uniformTreeRoot m code).val (pairSnd (pairSnd code)))

/-- Consume one address bit and select its child from the uniform iterated output. -/
def uniformTreePathStep (C : List Bool → List Bool) (m : List Bool → ℕ)
    (code : List Bool) : List Bool :=
  let input := pairFst code
  let word := pairFst (pairSnd code)
  let path := pairSnd (pairSnd code)
  if path = [] then code else
    let output := uniformIteratedMap C m (pair input word)
    pair input (pair (blockOf (m input) output (if path.getD 0 false then 1 else 0)) (path.drop 1))

/-- Compute the label reached after consuming the entire address. -/
def uniformTreeDescend (C : List Bool → List Bool) (m : List Bool → ℕ)
    (code : List Bool) : List Bool :=
  let output := (uniformTreePathStep C m)^[(pairSnd (pairSnd code)).length]
    (uniformTreeInitial m code)
  pairFst (pairSnd output)

/-- One encoded path step computes the same selected child as the finite iterated map. -/
theorem uniformTreePathStep_encoded (C : List Bool → List Bool) (m : List Bool → ℕ)
    (input : List Bool) (word : List.Vector Bool (m input)) (path : List Bool) :
    uniformTreePathStep C m (pair input (pair word.val path)) =
      let next := descendStep (iteratedMap (uniformTransition C m input)) (word, path)
      pair input (pair next.1.val next.2) := by
  simp only [uniformTreePathStep, pairFst_pair, pairSnd_pair]
  cases path with
  | nil => rfl
  | cons bit rest =>
      simp only [List.cons_ne_nil, ↓reduceIte, List.getD_cons_zero, List.drop_succ_cons,
        List.drop_zero]
      rw [uniformIteratedMap_pair]
      dsimp only
      rw [blockOf_word_pair]
      cases bit <;> rfl

/-- Every encoded prefix of the traversal follows the corresponding finite-state descent run. -/
theorem uniformTreePath_state (C : List Bool → List Bool) (m : List Bool → ℕ)
    (code : List Bool) (rounds : ℕ) :
    (uniformTreePathStep C m)^[rounds] (uniformTreeInitial m code) =
      let root := uniformTreeRoot m code
      let next := descendRun (iteratedMap (uniformTransition C m (pairFst code))) root
        (pairSnd (pairSnd code)) rounds
      pair (pairFst code) (pair next.1.val next.2) := by
  induction rounds with
  | zero => rfl
  | succ rounds ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp only
      rw [descendRun_succ]
      exact uniformTreePathStep_encoded C m (pairFst code) _ _

/-- The encoded traversal length is a constant prefix plus its remaining address length. -/
theorem uniformTreePath_length (C : List Bool → List Bool) (m : List Bool → ℕ)
    (code : List Bool) (rounds : ℕ) :
    ((uniformTreePathStep C m)^[rounds] (uniformTreeInitial m code)).length =
      let root := uniformTreeRoot m code
      let next := descendRun (iteratedMap (uniformTransition C m (pairFst code))) root
        (pairSnd (pairSnd code)) rounds
      2 * (pairFst code).length + 2 * m (pairFst code) + next.2.length + 4 := by
  rw [uniformTreePath_state]
  dsimp only
  rw [pair_length, pair_length]
  have hwidth : (descendRun (iteratedMap (uniformTransition C m (pairFst code)))
      (uniformTreeRoot m code)
      (pairSnd (pairSnd code)) rounds).1.val.length = m (pairFst code) :=
    List.Vector.toList_length _
  rw [hwidth]
  omega

/-- Initial root normalization is uniform polynomial-time. -/
theorem uniformTreeInitial_mem_FP {m : List Bool → ℕ} (hm : UnaryFn m) :
    uniformTreeInitial m ∈ FP := by
  have hroot := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have hpath := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  exact mem_FP_pair pairFst_mem_FP
    (mem_FP_pair (fitTo_mem_FP (hm.comp pairFst_mem_FP) hroot) hpath)

/-- One child-selection step is uniform polynomial-time. -/
theorem uniformTreePathStep_mem_FP {C : List Bool → List Bool} {m : List Bool → ℕ}
    (hC : C ∈ FP) (hm : UnaryFn m) : uniformTreePathStep C m ∈ FP := by
  have hroot := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have hpath := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have hwidth := hm.comp pairFst_mem_FP
  have houtput := mem_FP_comp (mem_FP_pair pairFst_mem_FP hroot) (uniformIteratedMap_mem_FP hC hm)
  have hbranch := UnaryFn.ite (FPPred.getBit hpath (UnaryFn.const 0))
    (UnaryFn.const 1) (UnaryFn.const 0)
  have hnext := mem_FP_pair pairFst_mem_FP (mem_FP_pair
    (blockOf_mem_FP hwidth houtput hbranch) (drop_mem_FP hpath (UnaryFn.const 1)))
  exact FPPred.ite_mem_FP
    (LinearProgramming.FPPred.eqString hpath (constFn_mem_FP [])) id_mem_FP hnext

/-- Following the entire address is uniform polynomial-time. -/
theorem uniformTreeDescend_mem_FP {C : List Bool → List Bool} {m : List Bool → ℕ}
    (hC : C ∈ FP) (hm : UnaryFn m) : uniformTreeDescend C m ∈ FP := by
  have hpath := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have hloop := iterate_mem_FP_of_step_le (uniformTreePathStep_mem_FP hC hm)
    (uniformTreeInitial_mem_FP hm) (UnaryFn.length hpath).mem_FP 0 (by
      intro code rounds _
      rw [uniformTreePath_length, uniformTreePath_length]
      dsimp only
      rw [descendRun_succ]
      have hremaining := descendStep_length_le
        (iteratedMap (uniformTransition C m (pairFst code)))
        (descendRun (iteratedMap (uniformTransition C m (pairFst code)))
          (uniformTreeRoot m code)
          (pairSnd (pairSnd code)) rounds)
      omega)
  apply mem_FP_of_eq (mem_FP_comp hloop (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP))
  intro code
  simp only [Function.comp_apply, List.length_replicate]
  rfl

/-- The total uniform traversal returns the recursively specified tree label. -/
theorem uniformTreeDescend_eq (C : List Bool → List Bool) (m : List Bool → ℕ)
    (code : List Bool) :
    uniformTreeDescend C m code =
      let root := uniformTreeRoot m code
      (treeDescend (iteratedMap (uniformTransition C m (pairFst code))) root
        (pairSnd (pairSnd code))).val := by
  unfold uniformTreeDescend
  rw [uniformTreePath_state]
  dsimp only
  rw [descendRun_full]
  simp only [pairFst_pair, pairSnd_pair]

/-- Matching raw traversal fields gives the tree label at the specified input and exact root. -/
theorem uniformTreeDescend_of_fields (C : List Bool → List Bool) (m : List Bool → ℕ)
    (code input : List Bool) (root : List.Vector Bool (m input)) (path : List Bool)
    (hinput : pairFst code = input) (hroot : pairFst (pairSnd code) = root.val)
    (hpath : pairSnd (pairSnd code) = path) :
    uniformTreeDescend C m code =
      (treeDescend (iteratedMap (uniformTransition C m input)) root path).val := by
  subst input
  rw [uniformTreeDescend_eq]
  have hword : uniformTreeRoot m code = root := by
    apply List.Vector.toList_injective
    change fitTo (m (pairFst code)) (pairFst (pairSnd code)) = root.val
    rw [hroot]
    exact fitTo_of_length root.property
  rw [hword, hpath]

/-- A paired exact root and path compute the recursively specified subtree label. -/
theorem uniformTreeDescend_pair (C : List Bool → List Bool) (m : List Bool → ℕ)
    (input : List Bool) (root : List.Vector Bool (m input)) (path : List Bool) :
    uniformTreeDescend C m (pair input (pair root.val path)) =
      (treeDescend (iteratedMap (uniformTransition C m input)) root path).val := by
  apply uniformTreeDescend_of_fields
  · exact pairFst_pair _ _
  · simp only [pairFst_pair, pairSnd_pair]
  · simp only [pairSnd_pair]

/-- Finite tree labels at uniform effective roots and paths are polynomial-time bitstrings. -/
theorem treeDescend_mem_FP {C input root path : List Bool → List Bool} {m : List Bool → ℕ}
    (hC : C ∈ FP) (hm : UnaryFn m) (hinput : input ∈ FP) (hroot : root ∈ FP)
    (hpath : path ∈ FP) (hrootLength : ∀ z, (root z).length = m (input z)) :
    (fun z => (treeDescend (iteratedMap (uniformTransition C m (input z)))
      (⟨root z, hrootLength z⟩ : List.Vector Bool (m (input z))) (path z)).val) ∈ FP := by
  have htraversal := mem_FP_comp (mem_FP_pair hinput (mem_FP_pair hroot hpath))
    (uniformTreeDescend_mem_FP hC hm)
  apply mem_FP_of_eq htraversal
  intro z
  exact uniformTreeDescend_pair C m (input z) ⟨root z, hrootLength z⟩ (path z)

end RangeAvoidance
