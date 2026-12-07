import SchubertSandwich.Permanents.PermanentVerifier
import SchubertSandwich.RelativizedClasses.Padding
import SchubertSandwich.RelativizedClasses.WitnessCardinality

/-! # The zero-one permanent is an ordinary witness count -/

noncomputable section

namespace Permanents

open Complexity Encodings RelativizedClasses
open scoped Classical

private def permutationFields {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) : Fin (2 ^ n) :=
  ⟨(p i).val, (p i).isLt.trans Nat.lt_two_pow_self⟩

private theorem permutationFields_injective (n : ℕ) :
    Function.Injective (permutationFields (n := n)) := by
  intro p q h
  apply Equiv.ext
  intro i
  exact Fin.ext (congrArg (fun j : Fin (2 ^ n) => j.val) (congrFun h i))

private theorem read_matchingColumn {n : ℕ} (bits : Fin (n * n) → Bool) (i : Fin n) :
    matchingColumn n (List.ofFn bits) i.val = min (fixedFieldBitEquiv n n bits i).val n := by
  rw [fixedFieldBitEquiv_apply, fixedFields_val]
  rfl

private def matching_encoded {code : List Bool} (hcode : MatrixCodeValid code) :
    let n := matrixOrder code
    PerfectMatching (matrixEntries code n) ≃
      {bits : Fin (n * n) → Bool // pair code (List.ofFn bits) ∈ permanentMatchingVerifier} := by
  let n := matrixOrder code
  let e := fixedFieldBitEquiv n n
  have checked (bits : Fin (n * n) → Bool) :
      pair code (List.ofFn bits) ∈ permanentMatchingVerifier ↔
        matchingCheck code (List.ofFn bits) := by
    simp only [permanentMatchingVerifier, Set.mem_ofPred_eq, pairFst_pair, pairSnd_pair,
      hcode, true_and]
  have hread (p : Equiv.Perm (Fin n)) (i : Fin n) :
      matchingColumn n (List.ofFn (e.symm (permutationFields p))) i.val = (p i).val := by
    rw [read_matchingColumn]
    change min ((e (e.symm (permutationFields p))) i).val n = _
    rw [e.apply_symm_apply]
    exact min_eq_left (p i).isLt.le
  have haccept (matching : PerfectMatching (matrixEntries code n)) :
      matchingCheck code (List.ofFn (e.symm (permutationFields matching.val))) := by
    unfold matchingCheck
    dsimp only
    refine ⟨List.length_ofFn, ?_, ?_⟩
    · intro i hi
      let row : Fin n := ⟨i, hi⟩
      change matchingColumn n (List.ofFn (e.symm (permutationFields matching.val))) row.val < n ∧
        matrixBit code row.val (matchingColumn n
          (List.ofFn (e.symm (permutationFields matching.val))) row.val) = true
      rw [hread]
      exact ⟨(matching.val row).isLt, matching.property row⟩
    · intro i hi j hj heq
      let a : Fin n := ⟨i, hi⟩
      let b : Fin n := ⟨j, hj⟩
      change matchingColumn n (List.ofFn (e.symm (permutationFields matching.val))) a.val =
        matchingColumn n (List.ofFn (e.symm (permutationFields matching.val))) b.val at heq
      rw [hread, hread] at heq
      exact congrArg Fin.val (matching.val.injective (Fin.ext heq))
  refine Equiv.ofBijective (fun m =>
    ⟨e.symm (permutationFields m.val), (checked _).mpr (haccept m)⟩) ⟨?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    exact permutationFields_injective n (e.symm.injective (congrArg Subtype.val hab))
  · intro b
    have hb := (checked b.val).mp b.property
    let col : Fin n → Fin n := fun i =>
      ⟨matchingColumn n (List.ofFn b.val) i.val, (hb.2.1 i.val i.isLt).1⟩
    have hinj : Function.Injective col := by
      intro i j h
      exact Fin.ext (hb.2.2 i.val i.isLt j.val j.isLt (congrArg Fin.val h))
    let p : Equiv.Perm (Fin n) :=
      Equiv.ofBijective col ⟨hinj, Finite.surjective_of_injective hinj⟩
    let hp : PerfectMatching (matrixEntries code n) := ⟨p, fun i => (hb.2.1 i.val i.isLt).2⟩
    refine ⟨hp, Subtype.ext ?_⟩
    apply e.injective
    rw [e.apply_symm_apply]
    funext i
    apply Fin.ext
    change (col i).val = (e b.val i).val
    change matchingColumn n (List.ofFn b.val) i.val = (e b.val i).val
    rw [read_matchingColumn]
    have hc := (hb.2.1 i.val i.isLt).1
    rw [read_matchingColumn] at hc
    have hbnd : min (e b.val i).val n < n := hc
    change min (e b.val i).val n = (e b.val i).val
    exact min_eq_left (by omega)

private theorem perm01_eq_witnessCount (code : List Bool) :
    perm01 code =
      witnessCount permanentMatchingVerifier (matrixOrder code * matrixOrder code) code := by
  by_cases h : MatrixCodeValid code
  · rw [perm01, ite_eq_left h, witnessCount_eq_natCard]
    have hcard := permanent01_eq_card (matrixEntries code (matrixOrder code))
    simp only [← Nat.card_eq_fintype_card] at hcard
    exact hcard.trans (Nat.card_congr (matching_encoded h))
  · rw [perm01_of_invalid h]
    symm
    unfold witnessCount
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro bits _
    simp only [permanentMatchingVerifier, Set.mem_ofPred_eq, pairFst_pair, pairSnd_pair,
      h, false_and, not_false_eq_true]

/-- The totalized zero-one permanent belongs to the ordinary polynomial witness-count class. -/
theorem perm01_mem_SharpP : perm01 ∈ SharpP :=
  mem_SharpP_of_unary_length (matrixOrder_unary.mul matrixOrder_unary)
    permanentMatchingVerifier_mem_P perm01_eq_witnessCount

end Permanents
