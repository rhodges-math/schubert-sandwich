import SchubertSandwich.Paper.ConditionalDecoder.WireTableBundle

/-! # Add one gate with already numbered inputs -/

noncomputable section

namespace Sandwich

open Complexity Encodings RealAlgebraicSets

/-- Append a serialized gate that already refers to the original coordinates or earlier gates. -/
def appendChartGate (table gate : List Bool) : List Bool :=
  joinBitstringTables table (bitstringListCode [gate])

/-- The append writes one unary entry and its delimited word. -/
theorem appendChartGate_mem_FP {T G : List Bool → List Bool} (ht : T ∈ FP) (hg : G ∈ FP) :
    (fun x => appendChartGate (T x) (G x)) ∈ FP := by
  have halt := mem_FP_pair (constFn_mem_FP [true]) (mem_FP_pair hg (constFn_mem_FP []))
  exact joinBitstringTables_mem_FP ht (mem_FP_of_eq halt (fun z => by
    simp [bitstringListCode, bitstringListBody]))

/-- Appending one exact descriptor agrees with `TargetRationalProgram.push`. -/
theorem appendChartGate_spec {ι : Type*} {p : TargetRationalProgram ι} (index : ι → ℕ)
    (literals : RationalProgramLiterals p) (gate : ArithmeticGate (ι ⊕ Fin p.size))
    (q : ℚ) (sound : ∀ r, gate = .constant r → r = (q : ℝ)) :
    appendChartGate (chartProgramWord index literals) (chartArithmeticGateWord index q gate) =
      chartProgramWord index (literals.push gate q sound) := by
  let old (i : Fin p.size) := chartArithmeticGateWord index (literals.literal i) (p.gate i)
  let combined (i : Fin (p.size + 1)) := chartArithmeticGateWord index
    ((literals.push gate q sound).literal i) ((p.push gate).gate i)
  change joinBitstringTables (bitstringListCode (List.ofFn old))
    (bitstringListCode [chartArithmeticGateWord index q gate]) = bitstringListCode
      (List.ofFn combined)
  rw [joinBitstringTables_spec, List.ofFn_add]
  apply congrArg bitstringListCode
  congr 1
  · apply congrArg List.ofFn
    funext i
    have hbefore : (p.push gate).gate (i.castAdd 1) = p.gate i :=
      Fin.addCases_left (n := (Sandwich.onlyGate gate).size)
        (motive := fun j => ArithmeticGate (ι ⊕ Fin j.val)) (left := p.gate)
        (right := Sandwich.appendedGate p (Sandwich.onlyGate gate)) i
    have hliteral : (literals.push gate q sound).literal (i.castAdd 1) = literals.literal i :=
      Fin.addCases_left (n := 1) (motive := fun _ => ℚ) (left := literals.literal)
        (right := fun _ => q) i
    change chartArithmeticGateWord index (literals.literal i) (p.gate i) =
      chartArithmeticGateWord index ((literals.push gate q sound).literal (i.castAdd 1))
        ((p.push gate).gate (i.castAdd 1))
    rw [hbefore, hliteral]
  · rw [List.ofFn_succ, List.ofFn_zero]
    suffices combined ((0 : Fin 1).natAdd p.size) = chartArithmeticGateWord index q gate by
      rw [this]
    have hliteral : (literals.push gate q sound).literal ((0 : Fin 1).natAdd p.size) = q :=
      Fin.addCases_right (m := p.size) (n := 1) (motive := fun _ => ℚ) (left := literals.literal)
        (right := fun _ => q) 0
    let last : Fin (Sandwich.onlyGate gate).size := ⟨0, Nat.zero_lt_one⟩
    have hlast : (p.push gate).gate (last.natAdd p.size) =
        Sandwich.appendedGate p (Sandwich.onlyGate gate) last :=
      Fin.addCases_right (m := p.size) (n := (Sandwich.onlyGate gate).size)
        (motive := fun j => ArithmeticGate (ι ⊕ Fin j.val)) (left := p.gate)
        (right := Sandwich.appendedGate p (Sandwich.onlyGate gate)) last
    unfold combined
    rw [hliteral]
    change chartArithmeticGateWord index q ((p.push gate).gate (last.natAdd p.size)) = _
    rw [hlast]
    cases gate with
    | constant _ => rfl
    | add a b | sub a b | mul a b | div a b => cases a <;> cases b <;> rfl

end Sandwich
