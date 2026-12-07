import SchubertSandwich.Paper.SchubertOddInput
import SchubertSandwich.Paper.PieriInputRecognition
import SchubertSandwich.Paper.SignedCoefficientTraceCount
import SchubertSandwich.SchubertIntersections.PolynomialCoefficients
import SchubertSandwich.SchubertPolynomials.Products.SignedStructureExpansion
import SchubertSandwich.RelativizedClasses.ParityCounts

/-! # Signed path counting for the binary Schubert function -/

noncomputable section

namespace Sandwich

open Complexity Encodings SchubertIntersections SchubertPolynomial RelativizedClasses
open scoped Classical

/-- The nonnegative coefficient is the integer difference of the two signed path counts. -/
theorem schubert_eq_signedPathCounts (code : List Bool) :
    (schubert code : ℤ) = (schubertSignedPathCount false code : ℤ) -
      (schubertSignedPathCount true code : ℤ) := by
  by_cases h : PaperTripleValid code
  · let z := paperTripleToInternal code
    let hz := validPermutationTriple_translation h
    let u := inputPermutation 0 z hz
    let v := inputPermutation 1 z hz
    let w := inputPermutation 2 z hz
    have hp : schubertSignedPathCount false code =
        Fintype.card {a : StructurePathChoices u v w // positiveStructurePath u v w a = true} := by
      rw [schubertSignedPathCount, dite_eq_left h, Nat.card_eq_fintype_card]
      exact Fintype.card_congr (Equiv.subtypeEquivRight
        (fun a => by
          change structurePathResult u v w a = some (false, 0) ↔
            positiveStructurePath u v w a = true
          simp only [positiveStructurePath, decide_eq_true_eq]))
    have hn : schubertSignedPathCount true code =
        Fintype.card {a : StructurePathChoices u v w // negativeStructurePath u v w a = true} := by
      rw [schubertSignedPathCount, dite_eq_left h, Nat.card_eq_fintype_card]
      exact Fintype.card_congr (Equiv.subtypeEquivRight
        (fun a => by
          change structurePathResult u v w a = some (true, 0) ↔ negativeStructurePath u v w a = true
          simp only [negativeStructurePath, decide_eq_true_eq]))
    rw [schubert_of_translated hz, schubertCoefficient_eq_structureConst,
      structureConst_eq_signed_path_count, hp, hn]
  · simp [schubert_of_invalid h, schubertSignedPathCount, h]

/-- Schubert counting, viewed as an integer function, belongs to GapP. -/
theorem schubert_mem_GapP : (fun code => (schubert code : ℤ)) ∈ GapP :=
  ⟨schubertSignedPathCount false, schubertSignedPathCount true,
    schubertSignedPathCount_mem_SharpP false, schubertSignedPathCount_mem_SharpP true,
    schubert_eq_signedPathCounts⟩

/-- Odd Schubert coefficients form a parity counting language. -/
theorem schubertOdd_mem_ParityP : schubertOdd ∈ ParityP := by
  have h : schubertOdd = {code | Odd (schubert code : ℤ)} := by
    ext code
    change Odd (schubert code) ↔ Odd (schubert code : ℤ)
    rw [Int.odd_coe_nat]
  rw [h]
  exact mem_ParityP_of_GapP schubert_mem_GapP

/-- The signed count, parity language and polynomial-time recognition of the Pieri restriction. -/
theorem schubertParityMembership_spec :
    (fun code => (schubert code : ℤ)) ∈ GapP ∧ schubertOdd ∈ ParityP ∧
      ({code | SingleCyclePieriCode code} : Language) ∈ P :=
  ⟨schubert_mem_GapP, schubertOdd_mem_ParityP, singleCyclePieriCode_mem_P⟩

end Sandwich
