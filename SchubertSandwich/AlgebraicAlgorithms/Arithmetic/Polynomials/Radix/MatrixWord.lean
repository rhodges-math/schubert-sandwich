import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Polynomial.Grid
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.DetInterpolation
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Padded.DeterminantCircuit
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Convolution

/-! # Radix polynomials in a padded matrix frame -/

namespace RelativizedClasses

open Matrix PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Insert the input matrix into the padded radix coefficient frame. -/
noncomputable def radixMatrixWord {q n vars : ℕ} (hn : n ≤ 2 ^ q) (base : ℕ)
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin vars) ℤ)) : PolynomialMatrixWord q :=
  (PolynomialSystems.MatrixPadding.identityPad hn A).map (radixWordPolynomial base)

private theorem identityPad_degree_lt {q n vars : ℕ} (h : n ≤ 2 ^ q) {B : ℕ} (hB : 0 < B)
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin vars) ℤ))
    (hA : ∀ i j, (A i j).totalDegree < B) (i j : Fin (2 ^ q)) :
    (PolynomialSystems.MatrixPadding.identityPad h A i j).totalDegree < B := by
  unfold PolynomialSystems.MatrixPadding.identityPad
  split
  · split
    · exact hA _ _
    · simpa only [MvPolynomial.totalDegree_zero] using hB
  · split
    · simpa only [MvPolynomial.totalDegree_zero] using hB
    · split
      · simpa only [MvPolynomial.totalDegree_one] using hB
      · simpa only [MvPolynomial.totalDegree_zero] using hB

/-- Every entry fits the sample bank's coefficient frame. -/
theorem radixMatrixWord_natDegree {q n vars : ℕ} (hn : n ≤ 2 ^ q) (base : ℕ) (hb : 1 < base)
    (hW : base ^ vars ≤ 2 ^ q)
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin vars) ℤ))
    (hA : ∀ i j, (A i j).totalDegree < base) (i j : Fin (2 ^ q)) :
    ((radixMatrixWord hn base A) i j).natDegree < 2 ^ q := by
  have hDegree := natDegree_radixPolynomial_lt base hb _
    (identityPad_degree_lt hn (by omega) A hA i j)
  exact Polynomial.natDegree_map_le.trans_lt (hDegree.trans_le hW)

end RelativizedClasses
