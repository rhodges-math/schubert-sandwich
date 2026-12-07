import SchubertSandwich.Paper.SignedCoefficientTrace
import SchubertSandwich.Paper.PermutationInverseRead

/-! # Execution words recovered from a finite permutation triple -/

noncomputable section

namespace Sandwich

open Encodings Complexity LinearProgramming Schubert.FinPermutation SchubertPolynomial
open scoped BigOperators

/-- The execution permutation for the two factors and the output coefficient. -/
def dividedInputPermutation (word : Fin 3) (z : List Bool) (h : ValidPermutationTriple z) :
    Equiv.Perm (Fin (inputDimension z)) :=
  if word.val < 2 then (inputPermutation word z h)⁻¹ * Fin.revPerm
  else inputPermutation word z h

/-- Zero-based entries of a divided-difference execution permutation. -/
def dividedInputVector (word : Fin 3) (z : List Bool) (j : ℕ) : ℕ :=
  let n := inputDimension z
  if word.val < 2 then inverseEntry word z (n - 1 - j)
  else boundedTripleEntry n word.val j z

/-- The total raw reader produces bounded polynomial-time natural values. -/
theorem dividedInputVector_unary (word : Fin 3) {Z : List Bool → List Bool} {J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hJ : UnaryFn J) :
    UnaryFn (fun z => dividedInputVector word (Z z) (J z)) := by
  have hn := inputDimension_unary hZ
  by_cases hw : word.val < 2
  · simpa only [dividedInputVector, ite_eq_left hw] using
      inverseEntry_unary word hZ ((hn.sub (UnaryFn.const 1)).sub hJ)
  · simpa only [dividedInputVector, ite_eq_right hw] using
      boundedTripleEntry_unary hZ hn (UnaryFn.const word.val) hJ

private theorem dividedInputVector_le (word : Fin 3) (z : List Bool) (j : ℕ) :
    dividedInputVector word z j ≤ inputDimension z := by
  unfold dividedInputVector
  split
  · exact Nat.min_le_left _ _
  · exact boundedTripleEntry_le _ _ _ _

private theorem dividedInputVector_eq (word : Fin 3) (z : List Bool)
    (h : ValidPermutationTriple z) :
    ∀ j < inputDimension z,
      dividedInputVector word z j = permutationVector (dividedInputPermutation word z h) j := by
  intro j hj
  let p := inputPermutation word z h
  let i : Fin (inputDimension z) := ⟨j, hj⟩
  rw [show j = i.val from rfl, permutationVector_apply]
  by_cases hw : word.val < 2
  · rw [dividedInputVector, dividedInputPermutation, ite_eq_left hw, ite_eq_left hw]
    change inverseEntry word z (inputDimension z - 1 - i.val) = (p⁻¹ (Fin.rev i)).val
    rw [show inputDimension z - 1 - i.val = (Fin.rev i).val by
      simp only [Fin.val_rev]; omega, inverseEntry_eq word z h]
  · rw [dividedInputVector, dividedInputPermutation, ite_eq_right hw, ite_eq_right hw]
    exact (parsedPermutation_apply _ _ _ (validPermutationTriple_list z h word) i).symm

/-- The number of adjacent divided differences in a selected execution word. -/
def dividedWordLength (word : Fin 3) (z : List Bool) : ℕ :=
  naturalInversionCount (inputDimension z) (dividedInputVector word z)

/-- The execution length is a unary polynomial-time number. -/
theorem dividedWordLength_unary (word : Fin 3) {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn (fun z => dividedWordLength word (Z z)) := by
  have hn := inputDimension_unary hZ
  have hn' := hn.comp pairFst_mem_FP
  have hrow := UnaryFn.index.div hn'
  have hcol := UnaryFn.index.mod hn'
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hl := dividedInputVector_unary word hZ' hrow
  have hr := dividedInputVector_unary word hZ' hcol
  refine ((hn.mul hn).count ((FPPred.lt hrow hcol).and (FPPred.lt hr hl))).of_eq fun z => ?_
  simp only [dividedWordLength, naturalInversionCount, Function.comp_apply,
    pairFst_pair, pairSnd_pair, List.length_replicate]

/-- Read the label of the adjacent divided difference in forward execution order. -/
def dividedWordLabel (word : Fin 3) (z : List Bool) (j : ℕ) : ℕ :=
  let n := inputDimension z
  leastAdjacentDescent n (adjacentSortingIter n (dividedInputVector word z) j)

private theorem descentAfterSort_unary {N J : List Bool → ℕ} {A : List Bool → ℕ → ℕ}
    (hn : UnaryFn N) (hj : UnaryFn J)
    (ha : UnaryFn (fun z => A (pairFst z) (pairSnd z).length))
    (hbound : ∀ z, ∀ i < N z, A z i ≤ N z) :
    UnaryFn (fun z => leastAdjacentDescent (N z) (adjacentSortingIter (N z) (A z) (J z))) := by
  let W : List Bool → ℕ := fun z => sortingWidth (N z)
  let X : List Bool → List Bool := fun z => vecStr (W z) (fun i => (A z i : ℤ)) (N z)
  have hw : UnaryFn W := hn.add (UnaryFn.const 2)
  have hx : X ∈ FP := vecStr_mem_FP hn (WordFn.ofNat (hw.comp pairFst_mem_FP) ha)
  have hlen (z : List Bool) : (X z).length = N z * W z := length_vecStr _ _ _
  have hstep := adjacentSortingIterStr_mem_FP hn hw hj hx hlen
  refine (rawAdjacentDescent_unary hn hw hstep).of_eq fun z => ?_
  have hb (i : ℕ) (hi : i < N z) : A z i < 2 ^ W z :=
    (hbound z i hi).trans_lt (lt_two_pow_sortingWidth _)
  have he := adjacentSortingIterStr_vecStr (N z) (W z) (A z) hb (J z)
  have hs := adjacentSortingIter_forall (n := N z) (a := A z)
    (P := fun m => m < 2 ^ W z) hb (J z)
  exact (congrArg (rawAdjacentDescent (N z) (W z)) he).trans
    (rawAdjacentDescent_vecStr (N z) (W z) _ hs)

/-- Sorting supplies any execution label in unary polynomial time. -/
theorem dividedWordLabel_unary (word : Fin 3) {Z : List Bool → List Bool} {J : List Bool → ℕ}
    (hZ : Z ∈ FP) (hJ : UnaryFn J) : UnaryFn (fun z => dividedWordLabel word (Z z) (J z)) :=
  descentAfterSort_unary (inputDimension_unary hZ) hJ
    (dividedInputVector_unary word (mem_FP_comp pairFst_mem_FP hZ) UnaryFn.index)
    (fun z i _ => dividedInputVector_le word (Z z) i)

private theorem inversionCount_congr {n : ℕ} {a b : ℕ → ℕ} (h : ∀ i < n, a i = b i) :
    naturalInversionCount n a = naturalInversionCount n b := by
  rw [naturalInversionCount_eq_card, naturalInversionCount_eq_card]
  congr 1
  apply Finset.filter_congr
  intro p _
  rw [h _ p.1.isLt, h _ p.2.isLt]

/-- The queried length equals the length of the polynomial divided-difference word. -/
theorem dividedWordLength_eq (word : Fin 3) (z : List Bool) (h : ValidPermutationTriple z) :
    dividedWordLength word z = (coefficientDDWord (dividedInputPermutation word z h)).length := by
  rw [coefficientDDWord_length]
  exact (inversionCount_congr (dividedInputVector_eq word z h)).trans
    (naturalInversionCount_permutationVector _)

private theorem coefficientDDWord_label {n : ℕ} (p : Equiv.Perm (Fin n))
    (j : Fin (coefficientDDWord p).length) :
    ((canonicalSortingWord p).map Fin.val).getD j.val 0 =
      ((coefficientDDWord p)[j.val]).left.val := by
  have hw : coefficientDDWord p = (canonicalSortingWord p).map adjacentPositionOfIndex := by
    simp only [coefficientDDWord, canonicalReducedWord, List.map_reverse, List.reverse_reverse]
  have he := congrArg (fun l : List (AdjacentPosition n) => (l.map (·.left.val)).getD j.val 0) hw
  have ht : j.val < ((coefficientDDWord p).map (·.left.val)).length := by
    simpa only [List.length_map] using j.isLt
  rw [List.getD_eq_getElem _ 0 ht, List.getElem_map, List.map_map] at he
  exact he.symm

/-- The queried label is the left position of the corresponding polynomial operator. -/
theorem dividedWordLabel_eq (word : Fin 3) (z : List Bool) (h : ValidPermutationTriple z)
    (j : Fin (coefficientDDWord (dividedInputPermutation word z h)).length) :
    dividedWordLabel word z j.val =
      ((coefficientDDWord (dividedInputPermutation word z h))[j.val]).left.val := by
  let p := dividedInputPermutation word z h
  have hj : j.val < length p := by simpa only [coefficientDDWord_length] using j.isLt
  exact (leastAdjacentDescent_congr
    (adjacentSortingIter_congr (dividedInputVector_eq word z h) j.val)).trans
    ((canonicalSortingWord_query p j.val hj).trans (coefficientDDWord_label p j))

end Sandwich
