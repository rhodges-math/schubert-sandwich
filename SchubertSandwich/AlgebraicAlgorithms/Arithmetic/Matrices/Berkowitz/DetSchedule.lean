import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.CoefficientBank
import Mathlib.Algebra.Ring.Parity

/-! # The bit circuit for an exact modular determinant -/

namespace PolynomialSystems.Berkowitz

open RelativizedClasses Matrix

/-- The determinant word is the final characteristic coefficient, with the
sign determined by the matrix order. -/
def determinantReadGate (q n i : ℕ) : AddressedGate :=
  if Even n then .copy ((n * 2 ^ q) * 2 ^ q + i)
  else if i < 2 ^ q then .constant false
  else .copy ((n * 2 ^ q) * 2 ^ q + (i - 2 ^ q))

/-- The determinant schedule accepts the row-major modular words. -/
def berkowitzDeterminantSchedule (q n : ℕ) : LayerSchedule :=
  (berkowitzCoefficientBank q n).routeInto
    (if Even n then bitSource (2 ^ q) else wordSubtractSchedule q) (determinantReadGate q n)

private theorem coefficientLastWord {q n : ℕ} (A : MatrixWord q) (h : n + 1 ≤ 2 ^ q)
    (b : Fin (2 ^ q)) :
    (berkowitzCoefficientBank q n).contents (matrixWordBits A) (berkowitzCoefficientBank q n).depth
      ((n * 2 ^ q) * 2 ^ q + b.val) =
    modularBit (revCoefficients (restrictMatrixWord A ((Nat.le_succ n).trans h)) (Fin.last
      n)) b := by
  have he := berkowitzCoefficientBank_contents A h (Fin.last n) b
  simpa only [matrixTerm, matrixCell, Fin.val_castLE, Fin.val_last, Fin.val_zero,
    Nat.add_zero] using he

private theorem determinantReadGate_odd {q n : ℕ} (A : MatrixWord q) (h : n + 1 ≤ 2 ^ q)
    (hn : ¬Even n) :
    (fun j : Fin (wordSubtractSchedule q).literalCount => (determinantReadGate q n j.val).eval
      ((berkowitzCoefficientBank q n).contents (matrixWordBits A) (berkowitzCoefficientBank
        q n).depth)) =
      carryInputs (modularBit 0)
        (modularBit (revCoefficients (restrictMatrixWord A ((Nat.le_succ n).trans h))
          (Fin.last n))) := by
  funext j
  unfold determinantReadGate carryInputs
  rw [ite_eq_right hn]
  by_cases hj : j.val < 2 ^ q
  · rw [ite_eq_left hj, dite_eq_left hj, AddressedGate.eval]
    simp only [modularBit, ZMod.val_zero, Nat.zero_testBit]
  · rw [ite_eq_right hj, dite_eq_right hj, AddressedGate.eval]
    exact coefficientLastWord A h ⟨j.val - 2 ^ q, by have hj' : j.val < 2 * 2 ^ q := j.isLt; omega⟩

/-- Reading any output bit gives that bit of the modular determinant. -/
theorem berkowitzDeterminantSchedule_contents {q n : ℕ} (A : MatrixWord q) (h : n + 1 ≤ 2 ^ q)
    (b : Fin (2 ^ q)) :
    (berkowitzDeterminantSchedule q n).contents (matrixWordBits A) (berkowitzDeterminantSchedule
      q n).depth
      b.val = modularBit (restrictMatrixWord A ((Nat.le_succ n).trans h)).det b := by
  let M := restrictMatrixWord A ((Nat.le_succ n).trans h)
  rw [det_eq_product, product_eq]
  unfold berkowitzDeterminantSchedule
  by_cases hn : Even n
  · rw [ite_eq_left hn, LayerSchedule.routeInto_contents]
    rw [bitSource_contents, determinantReadGate, ite_eq_left hn, AddressedGate.eval,
      hn.neg_one_pow, one_mul]
    exact coefficientLastWord A h b
  · rw [ite_eq_right hn, LayerSchedule.routeInto_contents, determinantReadGate_odd A h hn,
      ← LayerSchedule.eval_eq_contents, wordSubtractSchedule_eval, zero_sub, neg_one_pow_eq_ite,
      ite_eq_right hn, neg_one_mul]

end PolynomialSystems.Berkowitz
