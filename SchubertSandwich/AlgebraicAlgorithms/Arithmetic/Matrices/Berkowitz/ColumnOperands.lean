import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.MomentGrid
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.Subtract

/-! # Operands for all entries of the Berkowitz coefficient columns -/

namespace PolynomialSystems.Berkowitz

open RelativizedClasses

/-- The unnegated entry of the column. Offset zero is given separately. -/
def unsignedColumnEntry {q n : ℕ} (A : MatrixWord q) (hn : n ≤ 2 ^ q) (r offset : Fin (2 ^ q)) :
    ZMod (2 ^ (2 ^ q)) :=
  if hr : r.val < n then
    if offset.val = 0 then 0
    else if offset.val = 1 then A r r
    else moment (indexedPrincipalRow A hn ⟨r.val, hr⟩) (indexedPrincipalColumn A hn ⟨r.val, hr⟩)
      (indexedPrincipalTail A hn ⟨r.val, hr⟩) (offset.val - 2)
  else 0

/-- Read the diagonal or one of the previously computed tail moments. -/
def unsignedColumnGate (q n : ℕ) (r offset bit : Fin (2 ^ q)) : AddressedGate :=
  let N := 2 ^ q
  if r.val < n then
    if offset.val = 0 then .constant false
    else if offset.val = 1 then .copy ((momentGridCore q).width + (matrixTerm r r bit).val)
    else .copy ((r.val * N + (offset.val - 2)) * (momentGridBank q).width + bit.val)
  else .constant false

/-- The unsigned column gate reads the bit selected from the matrix diagonal or the moment grid. -/
theorem unsignedColumnGate_eval {q n : ℕ} (A : MatrixWord q) (hn : n ≤ 2 ^ q) (r offset bit
    : Fin (2 ^ q)) :
    (unsignedColumnGate q n r offset bit).eval
        ((berkowitzMomentGrid q n).contents (matrixWordBits A) (berkowitzMomentGrid q n).depth) =
      modularBit (unsignedColumnEntry A hn r offset) bit := by
  unfold unsignedColumnGate unsignedColumnEntry
  by_cases hr : r.val < n
  · rw [ite_eq_left hr, dite_eq_left hr]
    by_cases h₀ : offset.val = 0
    · rw [ite_eq_left h₀, ite_eq_left h₀, AddressedGate.eval]
      simp only [modularBit, ZMod.val_zero, Nat.zero_testBit]
    · rw [ite_eq_right h₀, ite_eq_right h₀]
      by_cases h₁ : offset.val = 1
      · rw [ite_eq_left h₁, ite_eq_left h₁, AddressedGate.eval, momentGrid_retained A hn,
          matrixWordBits_term]
      · rw [ite_eq_right h₁, ite_eq_right h₁, AddressedGate.eval]
        let k : Fin (2 ^ q) := ⟨offset.val - 2, (Nat.sub_le _ _).trans_lt offset.isLt⟩
        exact momentGrid_contents A hn ⟨r.val, hr⟩ k bit
  · rw [ite_eq_right hr, dite_eq_right hr, AddressedGate.eval]
    simp only [modularBit, ZMod.val_zero, Nat.zero_testBit]

end PolynomialSystems.Berkowitz
