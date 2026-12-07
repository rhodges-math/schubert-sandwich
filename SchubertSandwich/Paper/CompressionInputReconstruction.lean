import SchubertSandwich.Encodings.PermutationInjective
import SchubertSandwich.Paper.CompressionDescription
import SchubertSandwich.Paper.PermutationCodes

/-! # Reconstructing the input from its permutation description

Canonical raw inputs are recovered from their three parsed permutations and their
unary accuracy. The fixed-width description header therefore recreates the identical input.
-/

namespace Sandwich

open Complexity Encodings RelativizedClasses

private theorem parsed_list_reconstruct (n component : ℕ) (code : List Bool)
    (h : BoundedPermutationList n component code) :
    List.ofFn (fun i => (parsedPermutation n component code h i).val) =
      boundedTripleList n component code := by
  unfold boundedTripleList
  rw [h.1]
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_map, List.length_range]
  · intro i _ _
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, parsedPermutation_apply]

private theorem validCode_paperValid {input : List Bool} (h : ValidCode input) :
    PaperTripleValid (pairFst input) := by
  by_contra hbad
  have hvalid := h.2.1
  rw [inputTriple, paperTripleToInternal_of_invalid hbad] at hvalid
  exact not_validPermutationTriple_nil hvalid

private theorem parsed_triple_reconstruct (z : List Bool) (hz : ValidPermutationTriple z) :
    encodeTriple (List.ofFn (fun i => (inputPermutation 0 z hz i).val))
      (List.ofFn (fun i => (inputPermutation 1 z hz i).val))
      (List.ofFn (fun i => (inputPermutation 2 z hz i).val)) = z := by
  have hlist (word : Fin 3) : List.ofFn (fun i => (inputPermutation word z hz i).val) =
      boundedTripleList (inputDimension z) word.val z :=
    parsed_list_reconstruct (inputDimension z) word.val z (validPermutationTriple_list z hz word)
  rw [hlist 0, hlist 1, hlist 2]
  exact hz.1

attribute [local irreducible] inputPermutation parsedPermutation inputTriple
  inputAccuracy inputCode paperTripleToInternal boundedTripleCode

/-- A canonical valid input is recovered from its parsed permutations and accuracy. -/
theorem validCode_reconstruct {input : List Bool} (h : ValidCode input) :
    let permutations := fun word => inputPermutation word (inputTriple input) h.2.1
    inputCode (List.ofFn (fun i => (permutations 0 i).val))
      (List.ofFn (fun i => (permutations 1 i).val))
      (List.ofFn (fun i => (permutations 2 i).val)) (inputAccuracy input) = input := by
  have htripleValid : ValidPermutationTriple (inputTriple input) := h.2.1
  let permutations := fun word => inputPermutation word (inputTriple input) htripleValid
  let encoded := inputCode (List.ofFn (fun i => (permutations 0 i).val))
    (List.ofFn (fun i => (permutations 1 i).val))
    (List.ofFn (fun i => (permutations 2 i).val)) (inputAccuracy input)
  change encoded = input
  have hn : 0 < inputDimension (inputTriple input) := by
    have hpositive := h.2.2
    change 1 ≤ inputDimension (inputTriple input) at hpositive
    omega
  have hencoded : ValidCode encoded :=
    validInput_inputCode_ofFn h.2.2 permutations (inputAccuracy input)
  have htriple : inputTriple encoded = inputTriple input :=
    (inputTriple_inputCode_ofFn hn permutations (inputAccuracy input)).trans
      (parsed_triple_reconstruct (inputTriple input) htripleValid)
  have hexternal : pairFst encoded = pairFst input :=
    paperTripleToInternal_injective (validCode_paperValid hencoded)
      (validCode_paperValid h) (by simpa only [inputTriple] using htriple)
  have haccuracy : inputAccuracy encoded = inputAccuracy input := by
    simp only [encoded, inputAccuracy_inputCode]
  calc
    encoded = pair (pairFst encoded) (unaryList (inputAccuracy encoded)) := hencoded.1
    _ = pair (pairFst input) (unaryList (inputAccuracy input)) := by rw [hexternal, haccuracy]
    _ = input := h.1.symm

/-- The description's fixed-width permutations reconstruct the same canonical raw input. -/
theorem compressionData_descriptionCode_of_valid {input : List Bool} (h : ValidCode input)
    (suffix : List Bool) :
    let permutations := fun word => inputPermutation word (inputTriple input) h.2.1
    compressionData (descriptionCode (inputRank input) (inputAccuracy input)
      (fixedPermutationBits permutations ++ suffix)) = input := by
  have htripleValid : ValidPermutationTriple (inputTriple input) := h.2.1
  let permutations := fun word => inputPermutation word (inputTriple input) htripleValid
  let code := descriptionCode (inputRank input) (inputAccuracy input)
    (fixedPermutationBits permutations ++ suffix)
  let external := permutationCode (inputRank input)
    (List.ofFn fun i => (permutations 0 i).val + 1)
    (List.ofFn fun i => (permutations 1 i).val + 1)
    (List.ofFn fun i => (permutations 2 i).val + 1)
  change compressionData code = input
  have hdecoded : compressionTriple code = external :=
    compressionTriple_descriptionCode (n := inputRank input) permutations (inputAccuracy input)
      suffix
  have haccuracy : decoderAccuracy code = inputAccuracy input :=
    decoderAccuracy_descriptionCode _ _ _
  calc
    compressionData code = accuracyPair external (inputAccuracy input) :=
      congrArg₂ accuracyPair hdecoded haccuracy
    _ = input := by
      have hfactory : accuracyPair external (inputAccuracy input) =
          inputCode (List.ofFn (fun i => (permutations 0 i).val))
            (List.ofFn (fun i => (permutations 1 i).val))
            (List.ofFn (fun i => (permutations 2 i).val)) (inputAccuracy input) := by
        simp only [external, inputCode, accuracyPair, inputRank, unaryList, List.length_ofFn,
          List.map_ofFn, Function.comp_def, Nat.succ_eq_add_one]
      rw [hfactory]
      exact validCode_reconstruct h

end Sandwich
