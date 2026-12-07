import SchubertSandwich.Encodings.BoundedLists

/-!
# Polynomial-time permutation-list validation

The parser checks length, bounded entries and injectivity using bounded unary quantifiers.
Canonical re-encoding rejects malformed data independently of the permutation conditions.
-/

noncomputable section

namespace Encodings

open Complexity LinearProgramming

/-- A parsed natural list has the length, range and injectivity conditions of a permutation. -/
def BoundedPermutationList (n listIndex : ℕ) (z : List Bool) : Prop :=
  tripleListLength listIndex z = n ∧
    (∀ i < n, boundedTripleEntry n listIndex i z < n) ∧
    ∀ i < n, ∀ j < n,
      boundedTripleEntry n listIndex i z = boundedTripleEntry n listIndex j z → i = j

/-- Permutation-list validation is polynomial-time for arbitrary unary bounds and list indices. -/
theorem boundedPermutationList_fpPred {Z : List Bool → List Bool} {N B : List Bool → ℕ}
    (hZ : Z ∈ FP) (hN : UnaryFn N) (hB : UnaryFn B) :
    FPPred fun z => BoundedPermutationList (N z) (B z) (Z z) := by
  have hZ1 := mem_FP_comp pairFst_mem_FP hZ
  have hN1 := hN.comp pairFst_mem_FP
  have hB1 := hB.comp pairFst_mem_FP
  have hentry1 := boundedTripleEntry_unary hZ1 hN1 hB1 UnaryFn.idx
  have hrange := FPPred.forall_lt hN (FPPred.lt hentry1 hN1)
  have hrange' : FPPred fun z => ∀ i < N z, boundedTripleEntry (N z) (B z) i (Z z) < N z := by
    apply hrange.of_iff
    intro z
    simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]
  have hZ2 := mem_FP_comp pairFst_mem_FP hZ1
  have hN2 := hN1.comp pairFst_mem_FP
  have hB2 := hB1.comp pairFst_mem_FP
  have hI := UnaryFn.idx.comp pairFst_mem_FP
  have hleft := boundedTripleEntry_unary hZ2 hN2 hB2 hI
  have hright := boundedTripleEntry_unary hZ2 hN2 hB2 UnaryFn.idx
  have himp : FPPred fun y =>
      boundedTripleEntry (N (pairFst (pairFst y))) (B (pairFst (pairFst y)))
          (pairSnd (pairFst y)).length (Z (pairFst (pairFst y))) =
        boundedTripleEntry (N (pairFst (pairFst y))) (B (pairFst (pairFst y)))
          (pairSnd y).length (Z (pairFst (pairFst y))) →
      (pairSnd (pairFst y)).length = (pairSnd y).length := by
    apply ((FPPred.eq hleft hright).not.or (FPPred.eq hI UnaryFn.idx)).of_iff
    intro y
    simp only [Function.comp_apply]
    omega
  have hinjective := FPPred.forall_lt hN (FPPred.forall_lt hN1 himp)
  have hinjective' : FPPred fun z => ∀ i < N z, ∀ j < N z,
      boundedTripleEntry (N z) (B z) i (Z z) = boundedTripleEntry (N z) (B z) j (Z z) → i = j := by
    apply hinjective.of_iff
    intro z
    simp only [pairFst_pair, pairSnd_pair, List.length_replicate]
  exact (FPPred.eq (tripleListLength_unary hZ hB) hN).and (hrange'.and hinjective')

/-- Three canonical natural lists encode permutations of one common finite set. -/
def ValidPermutationTriple (z : List Bool) : Prop :=
  let n := tripleListLength 0 z
  boundedTripleCode n z = z ∧ BoundedPermutationList n 0 z ∧
    BoundedPermutationList n 1 z ∧ BoundedPermutationList n 2 z

/-- Canonical triple parsing and all three permutation checks are polynomial-time. -/
theorem validPermutationTriple_fpPred : FPPred ValidPermutationTriple := by
  have hn := tripleListLength_unary id_mem_FP (UnaryFn.const 0)
  exact (boundedTripleCanonical_fpPred id_mem_FP hn).and
    ((boundedPermutationList_fpPred id_mem_FP hn (UnaryFn.const 0)).and
      ((boundedPermutationList_fpPred id_mem_FP hn (UnaryFn.const 1)).and
        (boundedPermutationList_fpPred id_mem_FP hn (UnaryFn.const 2))))

/-- A validated bounded list determines a permutation of its finite index set. -/
def parsedPermutation (n listIndex : ℕ) (z : List Bool) (h : BoundedPermutationList n listIndex z) :
    Equiv.Perm (Fin n) :=
  let f : Fin n → Fin n := fun i =>
    ⟨boundedTripleEntry n listIndex i.val z, h.2.1 i.val i.isLt⟩
  have hinj : Function.Injective f := by
    intro i j hij
    exact Fin.ext (h.2.2 i.val i.isLt j.val j.isLt (congrArg Fin.val hij))
  Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩

/-- The forward value of the parsed permutation is the polynomial-time bounded list entry. -/
theorem parsedPermutation_apply (n listIndex : ℕ) (z : List Bool)
    (h : BoundedPermutationList n listIndex z) (i : Fin n) :
    (parsedPermutation n listIndex z h i).val = boundedTripleEntry n listIndex i.val z := rfl

private theorem listOf_ofFn_fin3 {n : ℕ} (f : Fin 3 → Fin n → ℕ) (word : Fin 3) :
    listOf (List.ofFn (f 0)) (List.ofFn (f 1)) (List.ofFn (f 2)) word.val =
      List.ofFn (f word) := by
  fin_cases word <;> rfl

/-- A bounded entry of three finite vectors is recovered exactly from its canonical code. -/
theorem boundedTripleEntry_encodeTriple_ofFn {n : ℕ} (f : Fin 3 → Fin n → Fin n)
    (word : Fin 3) (i : Fin n) :
    boundedTripleEntry n word.val i.val
      (encodeTriple (List.ofFn (fun i => (f 0 i).val)) (List.ofFn (fun i => (f 1 i).val))
        (List.ofFn (fun i => (f 2 i).val))) = (f word i).val := by
  rw [boundedTripleEntry_encodeTriple n _ _ _ word.isLt,
    listOf_ofFn_fin3 (fun word i => (f word i).val)]
  have hi : i.val < (List.ofFn (fun j => (f word j).val)).length := by
    simpa only [List.length_ofFn] using i.isLt
  rw [List.getD_eq_getElem _ _ hi]
  simpa only [List.getElem_ofFn] using Nat.min_eq_left (f word i).isLt.le

/-- Three injective finite vectors satisfy all parsed permutation-list conditions. -/
theorem boundedPermutationList_encodeTriple_ofFn {n : ℕ} (f : Fin 3 → Fin n → Fin n)
    (hinj : ∀ word, Function.Injective (f word)) (word : Fin 3) :
    BoundedPermutationList n word.val
      (encodeTriple (List.ofFn (fun i => (f 0 i).val)) (List.ofFn (fun i => (f 1 i).val))
        (List.ofFn (fun i => (f 2 i).val))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [tripleListLength_encodeTriple _ _ _ word.isLt,
      listOf_ofFn_fin3 (fun word i => (f word i).val), List.length_ofFn]
  · intro i hi
    rw [boundedTripleEntry_encodeTriple_ofFn f word ⟨i, hi⟩]
    exact (f word ⟨i, hi⟩).isLt
  · intro i hi j hj he
    rw [boundedTripleEntry_encodeTriple_ofFn f word ⟨i, hi⟩,
      boundedTripleEntry_encodeTriple_ofFn f word ⟨j, hj⟩] at he
    exact congrArg Fin.val (hinj word (Fin.ext he))

/-- Canonically encoded finite permutations always pass the complete triple parser. -/
theorem validPermutationTriple_encodeTriple_ofFn {n : ℕ} (f : Fin 3 → Equiv.Perm (Fin n)) :
    ValidPermutationTriple
      (encodeTriple (List.ofFn (fun i => (f 0 i).val)) (List.ofFn (fun i => (f 1 i).val))
        (List.ofFn (fun i => (f 2 i).val))) := by
  have hdim : tripleListLength 0
      (encodeTriple (List.ofFn (fun i => (f 0 i).val)) (List.ofFn (fun i => (f 1 i).val))
        (List.ofFn (fun i => (f 2 i).val))) = n := by
    rw [tripleListLength_encodeTriple _ _ _ (by decide : 0 < 3)]
    simp only [listOf_zero, List.length_ofFn]
  dsimp only [ValidPermutationTriple]
  rw [hdim]
  refine ⟨?_, boundedPermutationList_encodeTriple_ofFn _ (fun word => (f word).injective) 0,
    boundedPermutationList_encodeTriple_ofFn _ (fun word => (f word).injective) 1,
    boundedPermutationList_encodeTriple_ofFn _ (fun word => (f word).injective) 2⟩
  apply boundedTripleCode_encodeTriple
  all_goals
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (f _ i).isLt.le

/-- The permutation parsed from its canonical finite-vector code is the original permutation. -/
theorem parsedPermutation_encodeTriple_ofFn {n : ℕ} (f : Fin 3 → Equiv.Perm (Fin n))
    (word : Fin 3)
    (h : BoundedPermutationList n word.val
      (encodeTriple (List.ofFn (fun i => (f 0 i).val)) (List.ofFn (fun i => (f 1 i).val))
        (List.ofFn (fun i => (f 2 i).val)))) :
    parsedPermutation n word.val
      (encodeTriple (List.ofFn (fun i => (f 0 i).val)) (List.ofFn (fun i => (f 1 i).val))
        (List.ofFn (fun i => (f 2 i).val))) h = f word := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  rw [parsedPermutation_apply]
  exact boundedTripleEntry_encodeTriple_ofFn (fun word i => f word i) word i

end Encodings
