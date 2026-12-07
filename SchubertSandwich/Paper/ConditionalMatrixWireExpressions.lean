import SchubertSandwich.Paper.ConditionalComplexWireExpressions
import SchubertSandwich.CompactIncidence.TargetCoordinates

/-! # Rational real arithmetic for one matrix product and the target readout -/

noncomputable section

namespace Sandwich

open CompactIncidence

/-- A square complex matrix whose entries are rational wire expressions. -/
abbrev MatrixWireExpr (ι : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) (ComplexWireExpr ι)

namespace MatrixWireExpr

/-- Evaluate every matrix entry. -/
def eval {ι : Type*} {n : ℕ} (M : MatrixWireExpr ι n) (x : ι → ℝ) :
    Matrix (Fin n) (Fin n) ℂ := fun i j => (M i j).eval x

/-- The symbolic product uses a finite accumulator for each entry. -/
def product {ι : Type*} {n : ℕ} (A B : MatrixWireExpr ι n) : MatrixWireExpr ι n :=
  fun i j => ComplexWireExpr.sum (List.ofFn fun k : Fin n => (A i k).mul (B k j))

/-- Evaluating the entry expressions gives ordinary complex matrix multiplication. -/
theorem eval_product {ι : Type*} {n : ℕ} (A B : MatrixWireExpr ι n) (x : ι → ℝ) :
    (product A B).eval x = A.eval x * B.eval x := by
  ext i j
  simp only [eval, product, ComplexWireExpr.eval_sum, List.map_ofFn,
    Function.comp_apply, ComplexWireExpr.eval_mul, Matrix.mul_apply, List.sum_ofFn]

/-- If the two input matrices are saved references, an output entry uses at most (8n+2) gates. -/
theorem product_gates_of_wires {ι : Type*} {n : ℕ} (A B : MatrixWireExpr ι n)
    (hA : ∀ i j, (A i j).gates = 0) (hB : ∀ i j, (B i j).gates = 0)
    (i j : Fin n) : ((product A B) i j).gates = 8 * n + 2 := by
  simp only [product, ComplexWireExpr.gates_sum, List.map_ofFn, List.length_ofFn,
    Function.comp_apply,
    ComplexWireExpr.gates_mul, hA, hB, add_zero, mul_zero, zero_add, List.sum_ofFn]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  omega

/-- Adjoining a matrix transposes its wire references and conjugates each entry. -/
def adjoint {ι : Type*} {n : ℕ} (A : MatrixWireExpr ι n) : MatrixWireExpr ι n :=
  fun i j => (A j i).conj

/-- The wire-level adjoint evaluates to the conjugate transpose. -/
theorem eval_adjoint {ι : Type*} {n : ℕ} (A : MatrixWireExpr ι n) (x : ι → ℝ) :
    (A.adjoint).eval x = star (A.eval x) := by
  ext i j
  simp only [eval, adjoint, Matrix.star_apply, ComplexWireExpr.eval_conj]

/-- Coordinate readout for the imaginary Hermitian part of one matrix. -/
def hermitianRead {ι : Type*} {n : ℕ} (A : MatrixWireExpr ι n) (i j : Fin n) :
    RationalWireExpr ι :=
  if i = j ∨ j < i then .mul (.literal (1 / 2 : ℚ)) (.add (A i j).2 (A j i).2)
  else .mul (.literal (1 / 2 : ℚ)) (.sub (A i j).1 (A j i).1)

/-- The coordinate readout agrees with the paper's diagonal-first real coordinate convention. -/
theorem eval_hermitianRead {ι : Type*} {n : ℕ} (A : MatrixWireExpr ι n) (x : ι → ℝ)
    (i j : Fin n) :
    (A.hermitianRead i j).eval x = hermitianCoords (imaginaryHermitian (A.eval x)) i j := by
  by_cases h : i = j
  · subst j
    simp [hermitianRead, RationalWireExpr.eval, hermitianCoords, imaginaryHermitian_re,
      eval, ComplexWireExpr.eval]
    ring
  · by_cases h' : j < i
    · simp [hermitianRead, h, h', RationalWireExpr.eval, hermitianCoords,
        imaginaryHermitian_re, eval, ComplexWireExpr.eval]
      ring
    · simp [hermitianRead, h, h', RationalWireExpr.eval, hermitianCoords,
        imaginaryHermitian_im, eval, ComplexWireExpr.eval]
      ring

end MatrixWireExpr

end Sandwich
