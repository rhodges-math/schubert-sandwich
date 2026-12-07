import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.Directory
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ConvolutionSeparated

/-! # Contiguous addresses for all reversed characteristic coefficients -/

namespace PolynomialSystems.Berkowitz

open Matrix Polynomial RelativizedClasses Complexity

/-- Collect each coefficient from the first column, filling unused words with zero. -/
def berkowitzDenseCoefficientRoute (q n wire : ℕ) : AddressedGate :=
  let s := 2 ^ q
  let degree := wire / s
  if degree ≤ n then .copy (degree * s * s + wire % s) else .constant false

/-- Route the first-column Berkowitz coefficients to the dense prefix of the reversed characteristic
polynomial. -/
abbrev berkowitzDenseCoefficients (q n : ℕ) : LayerSchedule :=
  (berkowitzCoefficientBank q n).routeInto (bitSource (2 ^ q * 2 ^ q))
    (berkowitzDenseCoefficientRoute q n)

/-- The polynomial prefix of the modular characteristic reversal is the output. -/
theorem berkowitzDenseCoefficients_eval {q n : ℕ} (h : n + 1 ≤ 2 ^ q)
    (A : MatrixWord q) (slot bit : Fin (2 ^ q)) :
    (berkowitzDenseCoefficients q n).circuit.eval (matrixWordBits A)
      (polynomialPrefixAddress slot bit) =
    modularBit ((restrictMatrixWord A ((Nat.le_succ n).trans h)).charpolyRev.coeff slot.val)
      bit := by
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents]
  change (berkowitzDenseCoefficientRoute q n (slot.val * 2 ^ q + bit.val)).eval _ = _
  simp only [berkowitzDenseCoefficientRoute, block_address_div slot bit, block_address_mod slot bit]
  by_cases hs : slot.val ≤ n
  · rw [ite_eq_left hs, AddressedGate.eval]
    let i : Fin (n + 1) := ⟨slot.val, Nat.lt_succ_of_le hs⟩
    have he := berkowitzCoefficientBank_contents A h i bit
    simpa only [matrixTerm, matrixCell, Fin.val_castLE, i, Fin.val_zero, Nat.add_zero,
      revCoefficients] using he
  · rw [ite_eq_right hs, AddressedGate.eval]
    have hz := coeff_eq_zero_of_natDegree_lt
      ((revDegree_le (restrictMatrixWord A ((Nat.le_succ n).trans h))).trans_lt
        (Nat.lt_of_not_ge hs))
    simp only [hz, modularBit, ZMod.val_zero, Nat.zero_testBit]

/-- Construct the dense characteristic coefficient directory from the unary word exponent and active
dimension. -/
theorem berkowitzDenseCoefficientsDirectory {q n : List Bool → ℕ}
    (hq : UnaryFn q) (hn : DirectoryNat n) :
    LayerDirectory (fun x => berkowitzDenseCoefficients (q x) (n x)) := by
  let size := DirectoryNat.twoPow hq
  apply (berkowitzCoefficientDirectory hq hn).routeInto (LayerDirectory.source (size.mul size))
  intro shape layer wire hs _ hw
  let s := size.comp hs
  let degree := hw.div s
  exact .branch (degree.le (hn.comp hs))
    (.copy (((degree.mul s).mul s).add (hw.mod s))) (DirectoryGate.constant false)

end PolynomialSystems.Berkowitz
