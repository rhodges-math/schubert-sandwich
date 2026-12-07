import SchubertSandwich.Paper.SignedCoefficientTraceEncode
import SchubertSandwich.Paper.SchubertInput
import SchubertSandwich.Encodings.PermutationCodeFP
import SchubertSandwich.RelativizedClasses.Padding
import SchubertSandwich.RelativizedClasses.WitnessCardinality

/-! # The two polynomial-time witness counts of signed Schubert paths -/

noncomputable section

namespace Sandwich

open Encodings Complexity RelativizedClasses SchubertPolynomial
open scoped Classical

/-- The constant paths of one sign for the permutations recovered from the input. -/
abbrev SignedInputPaths (negative : Bool) (z : List Bool) (h : ValidPermutationTriple z) :=
  {choices : InputPathChoices z h //
    structurePathResult (inputPermutation 0 z h) (inputPermutation 1 z h)
      (inputPermutation 2 z h) choices = some (negative, 0)}

/-- The exact checkpoint code for a signed constant path. -/
abbrev CheckedInputPaths (negative : Bool) (z : List Bool) :=
  {bits : List Bool // bits.length = dividedWitnessLength z ∧ DividedSignedChecked negative z bits}

private def signedPathOfCheckpoint (negative : Bool) (z : List Bool)
    (h : ValidPermutationTriple z) (bits : CheckedInputPaths negative z) :
    SignedInputPaths negative z h := by
  let choices := decodedProductChoices negative z bits.val h bits.property.2
  let trace := decodedProductCheckpoints z bits.val h
  have hvalid := decodedProductCheckpoints_valid negative z bits.val h bits.property.2
  refine ⟨choices, (productCheckpoints_existsUnique _ _ _ choices negative).mpr ?_⟩
  exact ⟨trace, hvalid, fun _ hother => productCheckpoints_unique hother hvalid⟩

/-- Every accepted checkpoint certificate corresponds to exactly one signed constant path. -/
def signedCheckpointEquiv (negative : Bool) (z : List Bool) (h : ValidPermutationTriple z) :
    CheckedInputPaths negative z ≃ SignedInputPaths negative z h :=
  Equiv.ofBijective (signedPathOfCheckpoint negative z h) ⟨by
    intro a b hab
    have hc := congrArg Subtype.val hab
    let A := decodedProductChoices negative z a.val h a.property.2
    let B := decodedProductChoices negative z b.val h b.property.2
    let tA := decodedProductCheckpoints z a.val h
    let tB := decodedProductCheckpoints z b.val h
    change A = B at hc
    have ha := decodedProductCheckpoints_valid negative z a.val h a.property.2
    have hb := decodedProductCheckpoints_valid negative z b.val h b.property.2
    change ProductCheckpointsValid (inputPermutation 0 z h) (inputPermutation 1 z h)
      (inputPermutation 2 z h) A tA negative at ha
    rw [hc] at ha
    have ht : tA = tB := productCheckpoints_unique ha hb
    apply Subtype.ext
    calc
      a.val = encodeProductCheckpoints A tA :=
        (encodeProductCheckpoints_recover negative z a.val h a.property.2 a.property.1).symm
      _ = encodeProductCheckpoints B tB := congrArg₂ encodeProductCheckpoints hc ht
      _ = b.val := encodeProductCheckpoints_recover negative z b.val h b.property.2 b.property.1,
    by
    intro p
    obtain ⟨trace, ht, _⟩ := (productCheckpoints_existsUnique _ _ _ p.val negative).mp p.property
    obtain ⟨hl, hchecked, hchoice⟩ := encodeProductCheckpoints_spec negative z h p.val trace ht
    exact ⟨⟨encodeProductCheckpoints p.val trace, hl, hchecked⟩, Subtype.ext hchoice⟩⟩

/-- Count the signed paths for a valid binary Schubert input, or zero for a malformed string. -/
def schubertSignedPathCount (negative : Bool) (code : List Bool) : ℕ :=
  if h : PaperTripleValid code then
    Nat.card (SignedInputPaths negative (paperTripleToInternal code)
      (validPermutationTriple_translation h))
  else 0

private def signedCheckpointVerifier (negative : Bool) : Language :=
  {wire | PaperTripleValid (pairFst wire) ∧
    (pairSnd wire).length = dividedWitnessLength (paperTripleToInternal (pairFst wire)) ∧
    DividedSignedChecked negative (paperTripleToInternal (pairFst wire)) (pairSnd wire)}

private theorem signedCheckpointVerifier_mem_P (negative : Bool) :
    signedCheckpointVerifier negative ∈ P := by
  have hZ := mem_FP_comp pairFst_mem_FP paperTripleToInternal_mem_FP
  have hvalid := paperTripleValid_fpPred.comp pairFst_mem_FP
  have hsize := FPPred.eq (UnaryFn.length pairSnd_mem_FP) (dividedWitnessLength_unary hZ)
  have hchecked := dividedSignedChecked_fp negative hZ pairSnd_mem_FP
  exact mem_P_of_fpPred (hvalid.and (hsize.and hchecked))

private theorem signedCheckpoint_count (negative : Bool) (code : List Bool)
    (hv : PaperTripleValid code) :
    Nat.card (CheckedInputPaths negative (paperTripleToInternal code)) =
      witnessCount (signedCheckpointVerifier negative)
        (dividedWitnessLength (paperTripleToInternal code)) code := by
  let z := paperTripleToInternal code
  let len := dividedWitnessLength z
  let listed (bits : List Bool) := bits.length = len ∧ DividedSignedChecked negative z bits
  let e : {w : Fin len → Bool // pair code (List.ofFn w) ∈ signedCheckpointVerifier negative} ≃
       CheckedInputPaths negative z :=
    (Equiv.subtypeEquivRight (q := fun w => listed (List.ofFn w)) (fun _ => by
      simp only [signedCheckpointVerifier, Set.mem_ofPred_eq, pairFst_pair, pairSnd_pair,
        hv, true_and, listed, z, len])).trans
      (exactWitnessListsEquiv len listed (fun _ h => h.1))
  rw [witnessCount, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr e.symm

/-- Validating the exact checkpoint certificate proves that each signed path count is in #P. -/
theorem schubertSignedPathCount_mem_SharpP (negative : Bool) :
    schubertSignedPathCount negative ∈ SharpP := by
  refine mem_SharpP_of_unary_length (dividedWitnessLength_unary paperTripleToInternal_mem_FP)
    (signedCheckpointVerifier_mem_P negative) (fun code => ?_)
  by_cases h : PaperTripleValid code
  · rw [schubertSignedPathCount, dite_eq_left h]
    have hpaths := signedCheckpointEquiv negative _ (validPermutationTriple_translation h)
    exact (Nat.card_congr hpaths.symm).trans (signedCheckpoint_count negative code h)
  · simp [schubertSignedPathCount, h, witnessCount, signedCheckpointVerifier]

end Sandwich
