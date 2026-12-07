import SchubertSandwich.Paper.SATCountingMetric
import SchubertSandwich.Paper.SchubertOddPieri
import SchubertSandwich.Permanents.OddThreeCNF
import SchubertSandwich.Permanents.PermanentParityFP
import SchubertSandwich.RelativizedClasses.ParityConsequences

/-! # Parity completeness and the parsimonious reduction consequence -/

noncomputable section

namespace Sandwich

open Complexity Encodings Permanents RelativizedClasses

attribute [local irreducible] satPieriQuery

/-- Requesting one low bit reduces odd 3-CNF to odd Schubert coefficients. -/
def satOddToSchubert : ManyOneReduction oddThreeCNF schubertOdd where
  query := guardedSATPieriQuery (fun _ => 1)
  query_mem_FP := guardedSATPieriQuery_mem_FP (UnaryFn.const 1)
  correct wire := by
    rw [mem_oddThreeCNF_iff_threeCNFCount]
    change Odd (threeCNFCount wire) ↔ Odd (schubert (guardedSATPieriQuery (fun _ => 1) wire))
    rw [Nat.odd_iff, Nat.odd_iff, guardedSATPieriQuery_parity wire]

/-- The many-one reduction only queries single-cycle Pieri inputs. -/
theorem satOddToSchubert_restricted (wire : List Bool) :
    SingleCyclePieriCode (satOddToSchubert.query wire) :=
  guardedSATPieriQuery_restricted (fun _ => Nat.one_pos) wire

/-- Parity counts, the oddness language, and the reduction at unary precision one. -/
theorem parityAndSchubertOdd_spec :
    (∀ L : Language, L ∈ ParityP ↔
      ∃ count : List Bool → ℕ, count ∈ SharpP ∧ ∀ code, code ∈ L ↔ Odd (count code)) ∧
    (∀ code, code ∈ schubertOdd ↔ Odd (schubert code)) ∧
      ∃ reduction : ManyOneReduction oddThreeCNF schubertOdd,
        (∀ code, SingleCyclePieriCode (reduction.query code)) ∧
        ∀ wire, ValidThreeCNFCode wire →
          reduction.query wire = satPieriQuery (pair wire (unaryList 1)) := by
  refine ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, satOddToSchubert, satOddToSchubert_restricted, ?_⟩
  intro wire h
  change guardedSATPieriQuery (fun _ => 1) wire = _
  rw [guardedSATPieriQuery, ite_eq_left h]

private def satOddToPieri : ManyOneReduction oddThreeCNF schubertOddPieri where
  query := satOddToSchubert.query
  query_mem_FP := satOddToSchubert.query_mem_FP
  correct wire := by
    change wire ∈ oddThreeCNF ↔ SingleCyclePieriCode (satOddToSchubert.query wire) ∧
      satOddToSchubert.query wire ∈ schubertOdd
    exact (satOddToSchubert.correct wire).trans
      ⟨fun h => ⟨satOddToSchubert_restricted wire, h⟩, And.right⟩

/-- Corollary 1.2 gives parity completeness on all inputs and on the single-cycle restriction. -/
theorem schubertOddComplete_spec : ParityPComplete schubertOdd ∧ ParityPComplete schubertOddPieri :=
  ⟨⟨schubertOdd_mem_ParityP, fun L h =>
      (oddThreeCNF_parityHard L h).trans ⟨satOddToSchubert⟩⟩,
    ⟨schubertOddPieri_mem_ParityP, fun L h => (oddThreeCNF_parityHard L h).trans ⟨satOddToPieri⟩⟩⟩

/-- Permanent parity equals determinant parity, so a parsimonious map collapses parity to P. -/
theorem noParsimoniousPermanent_spec :
    (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ),
      Int.ModEq 2 (Matrix.permanent M) M.det) ∧
    ∀ query : List Bool → List Bool, query ∈ FP →
      (∀ code, integerPermanent (query code) = (schubert code : ℤ)) → P = ParityP := by
  refine ⟨fun _ M => permanent_modEq_det M, ?_⟩
  intro query hquery hcount
  have htarget : ({wire | Odd (integerPermanent wire)} : Language) ∈ P := by
    have he : ({wire | Odd (integerPermanent wire)} : Language) = IntegerPermanentOdd := by
      ext wire
      exact Int.odd_iff
    rw [he]
    exact integerPermanentOdd_mem_P
  exact schubertOddComplete_spec.1.2.collapse
    ((oddReductionOfParsimonious query hquery hcount).mem_P htarget)

end Sandwich
