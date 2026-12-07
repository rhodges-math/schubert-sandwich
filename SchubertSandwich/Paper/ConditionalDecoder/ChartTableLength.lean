import SchubertSandwich.Paper.ConditionalDecoder.WireTableBundle

/-! # Bounds for exact serialized chart work tables -/

namespace Encodings

open Complexity

/-- Delimiting a table adds two bits per unary count entry and at most twice the entry width. -/
theorem bitstringListCode_length_le (xs : List (List Bool)) (width : ℕ)
    (fit : ∀ x ∈ xs, x.length ≤ width) :
    (bitstringListCode xs).length ≤ (2 * width + 4) * xs.length + 2 := by
  have hb : (bitstringListBody xs).length ≤ (2 * width + 2) * xs.length := by
    induction xs with
    | nil => simp [bitstringListBody]
    | cons x xs ih =>
      have hx := fit x List.mem_cons_self
      have ht := ih (fun y hy => fit y (List.mem_cons_of_mem _ hy))
      simp only [bitstringListBody, List.flatMap_cons, List.length_append, pair_length,
        List.length_nil,
        List.length_cons, Nat.mul_add, Nat.mul_one] at ht ⊢
      omega
  unfold bitstringListCode
  rw [pair_length, List.length_replicate]
  rw [show (2 * width + 4) * xs.length = 2 * xs.length + (2 * width + 2) * xs.length by ring]
  omega

end Encodings

namespace Sandwich

open Complexity Encodings RealAlgebraicSets

/-- Coordinate indices, constants, and strictly earlier references give a short arithmetic word. -/
theorem chartProgramWord_length_le {ι : Type*} {p : TargetRationalProgram ι} (index : ι → ℕ)
    (lits : RationalProgramLiterals p) (width : ℕ)
    (hc : ∀ i, (index i).size ≤ width) (hg : p.size.size ≤ width)
    (hl : ∀ i r, p.gate i = .constant r → (lits.literal i).num.natAbs.size + (lits.literal
      i).den.size ≤ width) :
    (chartProgramWord index lits).length ≤ (6 * width + 22) * p.size + 2 := by
  unfold chartProgramWord
  let words := List.ofFn fun i => chartArithmeticGateWord index (lits.literal i) (p.gate i)
  have h := bitstringListCode_length_le words (3 * width + 9) (fun word hw => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact chartArithmeticGateWord_length_bound index hc ((Nat.size_le_size i.isLt.le).trans hg)
      (lits.literal i) (p.gate i) (hl i))
  change (bitstringListCode words).length ≤ _
  dsimp only [words] at h
  simp only [List.length_ofFn] at h
  exact h.trans_eq (by ring)

/-- The encoded matrix output pointers are bounded by the same address width as the gates. -/
theorem chartWireTable_length_le {ι κ : Type*} {outputs : ℕ} (P : LabelledWires ι κ)
    (order : κ ≃ Fin outputs) (index : ι → ℕ) (lits : RationalProgramLiterals P.program)
    (width : ℕ) (hc : ∀ i, (index i).size ≤ width) (hg : P.program.size.size ≤ width)
    (hl : ∀ i r, P.program.gate i = .constant r →
      (lits.literal i).num.natAbs.size + (lits.literal i).den.size ≤ width) :
    (chartWireTable P order index lits).length ≤
      (12 * width + 44) * P.program.size + (2 * width + 6) * outputs + 8 := by
  have hgate := chartProgramWord_length_le index lits width hc hg hl
  let words := List.ofFn fun i => indexedChartWire index (P.output (order.symm i))
  have hout := bitstringListCode_length_le words (width + 1) (fun word hw => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    rcases P.output (order.symm i) with j | j
    · simp only [indexedChartWire, List.length_cons, Nat.size_eq_bits_len] at *
      exact Nat.add_le_add_right (hc j) 1
    · simp only [indexedChartWire, List.length_cons, Nat.size_eq_bits_len]
      simpa only [Nat.size_eq_bits_len] using Nat.add_le_add_right ((Nat.size_le_size
        j.isLt.le).trans hg) 1)
  dsimp only [words] at hout
  simp only [List.length_ofFn] at hout
  simp only [chartWireTable, pair_length]
  calc
    _ ≤ 2 * ((6 * width + 22) * P.program.size + 2) + 2 +
        ((2 * (width + 1) + 4) * outputs + 2) :=
      Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hgate) 2) hout
    _ = _ := by ring

end Sandwich
