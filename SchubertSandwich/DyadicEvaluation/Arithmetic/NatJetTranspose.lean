import SchubertSandwich.DyadicEvaluation.Arithmetic.NatJetBounds
import SchubertSandwich.DyadicEvaluation.Arithmetic.NatJetScalarMaps

/-!
# Transposed matrix derivative tables

Transposing every value and derivative matrix represents an adjoint factor after realification.
It preserves the common integer denominator and every entrywise magnitude bound.
-/

namespace DyadicEvaluation

open RationalRotations

/-- Transpose every matrix in a naturally indexed derivative table. -/
def natMatrixJetTranspose {R : Type*} (a : NatMatrixJet R) : NatMatrixJet R where
  value i j := a.value j i
  first u i j := a.first u j i
  second u v i j := a.second u v j i

/-- Restricting a transposed table gives the transpose of every finite matrix component. -/
theorem matrixJetOfNat_transpose {R : Type*} (n d : ℕ) (a : NatMatrixJet R) :
    matrixJetOfNat n d (natMatrixJetTranspose a) =
      (matrixJetOfNat n d a).map Matrix.transpose := rfl

/-- Scalar coefficient maps commute with transposing a derivative table. -/
theorem natMatrixJetTranspose_map {R S : Type*} (f : R → S) (a : NatMatrixJet R) :
    natMatrixJetMap f (natMatrixJetTranspose a) = natMatrixJetTranspose (natMatrixJetMap f a) :=
  rfl

/-- A common scalar denominator commutes with transposing all matrix derivatives. -/
theorem natMatrixJetTranspose_quotient (a : NatMatrixJet ℤ) (D : ℤ) :
    natMatrixJetQuotient (natMatrixJetTranspose a) D =
      natMatrixJetTranspose (natMatrixJetQuotient a D) := rfl

/-- Transposing an integer table preserves its finite entrywise magnitude bound. -/
theorem NatMatrixJetAbsBound.transpose {n d : ℕ} {a : NatMatrixJet ℤ} {M : ℤ}
    (ha : NatMatrixJetAbsBound n d a M) :
    NatMatrixJetAbsBound n d (natMatrixJetTranspose a) M := by
  intro i hi j hj
  exact ha j hj i hi

end DyadicEvaluation
