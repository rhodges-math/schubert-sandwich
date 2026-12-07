import SchubertSandwich.Paper.NonadjacentValidation
import SchubertSandwich.Paper.RestrictedPathCompactWords
import SchubertSandwich.Paper.RestrictedPathCheckedBits
import SchubertSandwich.Paper.RestrictedPathEquiv
import SchubertSandwich.RelativizedClasses.DecisionBridge

/-! # The compact checker enumerates precisely the crossing paths -/

noncomputable section

namespace Sandwich

open Complexity Encodings LinearProgramming RelativizedClasses SchubertIntersections
open scoped Classical

/-- Accept exactly the prescribed number of fields whose swaps pass the path checks. -/
def compactPathCheck (z witness : List Bool) : Prop :=
  witness.length = compactPathWitnessLength z ∧
    restrictedPathCheck z (expandPathWitness z witness)

/-- A compact path verifies only on a valid Monk input. -/
def compactPathVerifier : Language :=
  {a | NonadjacentSchubertCode (pairFst a) ∧
    compactPathCheck (paperTripleToInternal (pairFst a)) (pairSnd a)}

/-- Reading the compact fields and checking the resulting path is deterministic polynomial-time. -/
theorem compactPathVerifier_mem_P : compactPathVerifier ∈ P := by
  have hz := mem_FP_comp pairFst_mem_FP paperTripleToInternal_mem_FP
  have hw := pairSnd_mem_FP
  have hlen := FPPred.eq (UnaryFn.length hw) (compactPathLength_unary hz)
  have hcheck := restrictedPathCheck_fpPred.comp
    (mem_FP_pair hz (expandPathWitness_mem_FP hz hw))
  apply mem_P_of_fpPred (((nonadjacentSchubertCode_fpPred.comp pairFst_mem_FP).and
    (hlen.and hcheck)).of_iff _)
  intro a
  simp only [compactPathVerifier, compactPathCheck, Function.comp_apply, pairFst_pair, pairSnd_pair]
  rfl

attribute [local irreducible] inputDimension inputPermutation pathWitnessCode

private theorem expanded_active_endpoint {z witness : List Bool}
    (h : ValidPermutationTriple z) (cuts : List (Fin (inputDimension z - 1)))
    (hcuts : cuts.Pairwise (fun i j => i.val + 1 < j.val))
    (hv : inputPermutation 1 z h = (cuts.map simpleCutSwap).prod)
    (j : Fin cuts.length) {offset : ℕ} (hoffset : offset < 2) :
    pathEndpoint (inputDimension z) (expandPathWitness z witness) (cuts.get j).val offset =
      pathEndpoint (inputDimension z) witness j.val offset := by
  have hd := (pathCutDescent_iff_mem h cuts hcuts hv (cuts.get j)).mpr (cuts.get_mem j)
  rw [pathEndpoint_expand_active (cuts.get j).isLt hoffset hd, pathDescentCount_get h cuts hcuts hv]

private theorem compactPathEndpoints {z witness : List Bool} (hn : 0 < inputDimension z)
    (hvalid : ValidPermutationTriple z) (cuts : List (Fin (inputDimension z - 1)))
    (hcuts : cuts.Pairwise (fun i j => i.val + 1 < j.val))
    (hv : inputPermutation 1 z hvalid = (cuts.map simpleCutSwap).prod)
    (h : compactPathCheck z witness) (j : Fin cuts.length) :
    pathEndpoint (inputDimension z) witness j.val 0 < inputDimension z ∧
      pathEndpoint (inputDimension z) witness j.val 1 < inputDimension z := by
  have hb := restrictedPathCheck_endpoints hn h.2 (cuts.get j)
  rw [expanded_active_endpoint hvalid cuts hcuts hv j (by decide : 0 < 2),
    expanded_active_endpoint hvalid cuts hcuts hv j (by decide : 1 < 2)] at hb
  exact hb

private theorem compactPathExpand_inj {z : List Bool} (hn : 0 < inputDimension z)
    (hvalid : ValidPermutationTriple z) (cuts : List (Fin (inputDimension z - 1)))
    (hcuts : cuts.Pairwise (fun i j => i.val + 1 < j.val))
    (hv : inputPermutation 1 z hvalid = (cuts.map simpleCutSwap).prod)
    {a b : List Bool} (ha : compactPathCheck z a) (hb : compactPathCheck z b)
    (heq : expandPathWitness z a = expandPathWitness z b) : a = b := by
  have hlen : compactPathWitnessLength z = 2 * cuts.length * inputDimension z := by
    rw [compactPathWitnessLength, pathDescentCount_full hvalid cuts hcuts hv]
  apply pathWitnessEdges_injective (ha.1.trans hlen) (hb.1.trans hlen)
    (compactPathEndpoints hn hvalid cuts hcuts hv ha)
    (compactPathEndpoints hn hvalid cuts hcuts hv hb)
  funext i
  have hfield (offset : ℕ) (hoffset : offset < 2) :
      pathEndpoint (inputDimension z) a i.val offset =
        pathEndpoint (inputDimension z) b i.val offset := by
    have he := congrArg (fun bits =>
      pathEndpoint (inputDimension z) bits (cuts.get i).val offset) heq
    exact (expanded_active_endpoint hvalid cuts hcuts hv i hoffset).symm.trans
      (he.trans (expanded_active_endpoint hvalid cuts hcuts hv i hoffset))
  exact Prod.ext (Fin.ext (hfield 0 (by decide))) (Fin.ext (hfield 1 (by decide)))

private theorem compactPathExpand_surj {z target : List Bool} (hn : 0 < inputDimension z)
    (hvalid : ValidPermutationTriple z) (cuts : List (Fin (inputDimension z - 1)))
    (hcuts : cuts.Pairwise (fun i j => i.val + 1 < j.val))
    (hv : inputPermutation 1 z hvalid = (cuts.map simpleCutSwap).prod)
    (ht : restrictedPathCheck z target) :
    ∃ witness, compactPathCheck z witness ∧ expandPathWitness z witness = target := by
  let n := inputDimension z
  let bounds := restrictedPathCheck_endpoints hn ht
  let edges := fun i : Fin cuts.length => pathWitnessEdges target bounds (cuts.get i)
  let witness := pathWitnessCode edges
  have hencode : ∀ (i : Fin cuts.length) (offset : ℕ), offset < 2 →
      pathEndpoint n witness i.val offset = pathEndpoint n target (cuts.get i).val offset := by
    intro i offset hoffset
    have he := congrFun (pathWitnessEdges_pathWitnessCode edges) i
    have hs : offset = 0 ∨ offset = 1 := by omega
    rcases hs with rfl | rfl
    · exact congrArg (fun p : Fin n × Fin n => p.1.val) he
    · exact congrArg (fun p : Fin n × Fin n => p.2.val) he
  have hfields (j : Fin (n - 1)) (offset : ℕ) (hoffset : offset < 2) :
      pathEndpoint n (expandPathWitness z witness) j.val offset =
        pathEndpoint n target j.val offset := by
    by_cases hj : j ∈ cuts
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hj
      exact (expanded_active_endpoint hvalid cuts hcuts hv i hoffset).trans
        (hencode i offset hoffset)
    · have hd := fun he => hj ((pathCutDescent_iff_mem hvalid cuts hcuts hv j).mp he)
      have hi := ht.2.2 j.val j.isLt
      simp only [pathSlotCheck, ite_eq_right hd] at hi
      have hs : offset = 0 ∨ offset = 1 := by omega
      rcases hs with rfl | rfl
      · exact (pathEndpoint_expand_inactive j.isLt (by decide) hd).trans hi.1.symm
      · exact (pathEndpoint_expand_inactive j.isLt (by decide) hd).trans hi.2.symm
  have hbounds (j : Fin (n - 1)) :
      pathEndpoint n (expandPathWitness z witness) j.val 0 < n ∧
        pathEndpoint n (expandPathWitness z witness) j.val 1 < n := by
    rw [hfields j 0 (by decide), hfields j 1 (by decide)]
    exact bounds j
  have hsame : expandPathWitness z witness = target := by
    apply pathWitnessEdges_injective (length_expandPathWitness z witness) ht.length hbounds bounds
    funext i
    exact Prod.ext (Fin.ext (hfields i 0 (by decide))) (Fin.ext (hfields i 1 (by decide)))
  refine ⟨witness, ⟨?_, by rwa [hsame]⟩, hsame⟩
  change (pathWitnessCode edges).length = compactPathWitnessLength z
  rw [length_pathWitnessCode edges, compactPathWitnessLength,
    pathDescentCount_full hvalid cuts hcuts hv]

/-- Compact accepted strings enumerate the ordered saturated paths, each exactly once. -/
def compactPathEquiv {z : List Bool} (hn : 0 < inputDimension z) (hvalid : ValidPermutationTriple z)
    (cuts : List (Fin (inputDimension z - 1)))
    (hcuts : cuts.Pairwise (fun i j => i.val + 1 < j.val))
    (hv : inputPermutation 1 z hvalid = (cuts.map simpleCutSwap).prod) :
    {witness : List Bool // compactPathCheck z witness} ≃
      {edges : Fin cuts.length → Fin (inputDimension z) × Fin (inputDimension z) //
        MonkChain cuts.get (inputPermutation 0 z hvalid) (inputPermutation 2 z hvalid) edges} := by
  let expand :
      {witness : List Bool // compactPathCheck z witness} →
        {witness : List Bool // restrictedPathCheck z witness} :=
    fun w => ⟨expandPathWitness z w.val, w.property.2⟩
  have hinj : Function.Injective expand := by
    intro a b hab
    exact Subtype.ext (compactPathExpand_inj hn hvalid cuts hcuts hv a.property b.property
      (congrArg Subtype.val hab))
  have hsurj : Function.Surjective expand := by
    intro w
    obtain ⟨code, hcode, heq⟩ := compactPathExpand_surj hn hvalid cuts hcuts hv w.property
    exact ⟨⟨code, hcode⟩, Subtype.ext heq⟩
  have hsorted : cuts.SortedLT := (hcuts.imp (fun h => show _ < _ from by omega)).sortedLT
  exact (Equiv.ofBijective expand ⟨hinj, hsurj⟩).trans
    ((checkedWitnessEquiv hn hvalid cuts hcuts hv).trans
      (paddedMonkChainEquiv hn cuts hsorted (inputPermutation 0 z hvalid)
        (inputPermutation 2 z hvalid)))

end Sandwich
