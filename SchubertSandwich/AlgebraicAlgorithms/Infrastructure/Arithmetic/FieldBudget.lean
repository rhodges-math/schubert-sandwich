import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Arithmetic.FieldReservation
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Carry.AdderControlWords
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Carry.AdderDescription
import Mathlib.Data.Finset.Lattice.Fold

/-! # A shared linear cap for all compact fields of a circuit -/

namespace RelativizedClasses

open Complexity

/-- The compiled writer for a polynomial-time arithmetic field. -/
noncomputable def makeArithmeticField (f : List Bool → List Bool) (polytime : f ∈ FP)
    (expand : Bool) : ArithmeticFieldSpec :=
  ⟨f, registerTransform polytime, expand⟩

/-- Canonical exponent bits occupy no more cells than their numeric value. -/
theorem canonicalExponent_length (q : ℕ) : q.bits.length ≤ q := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

/-- The private blocks can be allocated at one common fixed width. -/
theorem arithmeticFields_tapeBudget {fields : ℕ} (spec : Fin fields → ArithmeticFieldSpec) :
    ∃ block : ℕ, ∀ i, (spec i).writer.workCount + 2 ≤ block := by
  classical
  exact ⟨Finset.univ.sup (fun i => (spec i).writer.workCount + 2),
    fun i => Finset.le_sup (f := fun j => (spec j).writer.workCount + 2) (Finset.mem_univ i)⟩

end RelativizedClasses
