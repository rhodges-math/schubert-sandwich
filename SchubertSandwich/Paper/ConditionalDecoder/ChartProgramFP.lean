import SchubertSandwich.Paper.ConditionalDecoder.ChartGateRetarget
import SchubertSandwich.Encodings.BitstringListRead
import SchubertSandwich.Paper.ConditionalDecoder.RecordWalkVerified
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.PhasedRecordWords

/-! # Uniformly emit an ordered table of compact gate descriptors -/

noncomputable section

namespace Sandwich

open Complexity Encodings LinearProgramming

/-- Access a gate description, using an empty word if the raw gate index is outside the program. -/
def chartProgramGateAt {ι : Type*} {p : TargetRationalProgram ι} (index : ι → ℕ)
    (literals : RationalProgramLiterals p) (gate : ℕ) : List Bool :=
  if h : gate < p.size then
    chartArithmeticGateWord index (literals.literal ⟨gate, h⟩) (p.gate ⟨gate, h⟩)
  else []

/-- Reading its indexed record gives exactly the gate description. -/
theorem chartProgramWord_get {ι : Type*} {p : TargetRationalProgram ι} (index : ι → ℕ)
    (literals : RationalProgramLiterals p) (i : Fin p.size) :
    bitstringListAt (chartProgramWord index literals) i.val =
      chartArithmeticGateWord index (literals.literal i) (p.gate i) := by
  unfold chartProgramWord
  rw [bitstringListAt_getElem, List.getElem_ofFn]
  simpa only [List.length_ofFn] using i.isLt

private theorem chartProgramWord_eq_range {ι : Type*} {p : TargetRationalProgram ι}
    (index : ι → ℕ) (literals : RationalProgramLiterals p) :
    chartProgramWord index literals =
      pair (List.replicate p.size true) ((List.range p.size).flatMap fun i =>
        pair (chartProgramGateAt index literals i) []) := by
  have between : List.ofFn (fun i => chartArithmeticGateWord index (literals.literal i)
    (p.gate i)) =
      (List.range p.size).map (chartProgramGateAt index literals) := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      have h : i < p.size := by simpa using hi
      rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]
      rw [chartProgramGateAt, dite_eq_left h]
  simp only [chartProgramWord, between, bitstringListCode, bitstringListBody, List.length_map,
    List.length_range, List.flatMap_map]

end Sandwich
