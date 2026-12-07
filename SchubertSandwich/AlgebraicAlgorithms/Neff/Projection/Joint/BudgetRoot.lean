import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Joint.BudgetDirectory
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Squarefree.Widths
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.ShapeWords

/-! # The shared arithmetic word computed from a root-approximation header -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The padded determinant frame fits both source factors even at the degree cap. -/
def neffRootMatrixSize (degree : ℕ) : ℕ := degree + degree + 1

/-- The first integral layer is a scaled monic factor of the source polynomial. -/
def neffJointLayerBits (degree bits : ℕ) : ℕ := integerMonicFactorCoefficientBits degree bits

/-- The auxiliary capacity accounts for both normalization stages. -/
def neffJointNormalizationCapacity (degree bits : ℕ) : ℕ :=
  let p := neffProjectionDegreeCap degree
  integerMultiplicityCapacity (neffRootMatrixSize degree) degree bits +
    integerMultiplicityCapacity (neffRootMatrixSize p) p
      (neffCoordinateWidth degree (neffJointLayerBits degree bits))

/-- The common exponent is the maximum of the arithmetic and normalization requirements. -/
def neffJointRootExponent (constant power : ℕ) (shape : List Bool) : ℕ :=
  let n := neffShapeDegree shape
  let b := neffShapeCoefficientBits shape
  let p := neffShapePrecision shape
  max (neffJointArithmeticExponent constant power n (neffJointLayerBits n b) p)
    (neffJointNormalizationCapacity n b).size

/-- The matrix size for the normalization of a degree-capped array is compact. -/
theorem neffRootMatrixSize_directory {degree : List Bool → ℕ} (hd : DirectoryNat degree) :
    DirectoryNat (fun x => neffRootMatrixSize (degree x)) :=
  (hd.add hd).add (.constant 1)

/-- The multiplicity layer's coefficient height has a compact directory. -/
theorem neffJointLayerBits_directory {degree bits : List Bool → ℕ}
    (hd : DirectoryNat degree) (hb : DirectoryNat bits) :
    DirectoryNat (fun x => neffJointLayerBits (degree x) (bits x)) :=
  hb.add (((hd.add ((hb.add (.constant 1)).mul hd)).add (.constant 1)).mul hd)

/-- Both balancing levels and both division bounds can be evaluated from the binary parameters. -/
theorem neffJointNormalizationCapacity_directory {degree bits : List Bool → ℕ}
    (hd : DirectoryNat degree) (hb : DirectoryNat bits) :
    DirectoryNat (fun x => neffJointNormalizationCapacity (degree x) (bits x)) := by
  let hp := neffProjectionDegreeCap_directory hd
  let hw := neffCoordinateWidth_directory hd (neffJointLayerBits_directory hd hb)
  exact (integerMultiplicityCapacity_directory (neffRootMatrixSize_directory hd) hd hb
    (integerMultiplicityLogDepth_unary hd)).add
    (integerMultiplicityCapacity_directory (neffRootMatrixSize_directory hp) hp hw
      (integerMultiplicityLogDepth_unary hp))

/-- Computing the exponent in unary takes polynomial time on the root-approximation header. -/
theorem neffJointRootExponent_unary (constant power : ℕ) :
    UnaryFn (neffJointRootExponent constant power) := by
  let hd := neffShapeDegree_directory
  let hb := neffShapeCoefficientBits_directory
  let hp := neffShapePrecision_directory
  exact (neffJointArithmeticExponent_unary constant power hd (neffJointLayerBits_directory
    hd hb) hp).max
    (neffJointNormalizationCapacity_directory hd hb).size_unary

private theorem scaleDivisionCapacity_mono {a b : ℕ} (h : a ≤ b) :
    fixedScaleDivisionCapacity (a + 1) a ≤ fixedScaleDivisionCapacity (b + 1) b := by
  unfold fixedScaleDivisionCapacity
  gcongr

private theorem remainderDeterminantBits_mono {size a b : ℕ} (h : a ≤ b) :
    remainderDeterminantBits size a ≤ remainderDeterminantBits size b :=
  Nat.mul_le_mul_right _ (Nat.add_le_add_left h _)

private theorem remainderNumeratorBits_mono {size a b : ℕ} (h : a ≤ b) :
    remainderNumeratorBits size a ≤ remainderNumeratorBits size b :=
  Nat.add_le_add (Nat.add_le_add_left (remainderDeterminantBits_mono h) _) h

private theorem integerMultiplicityPrefixBits_mono {size degree cap bits bitsCap : ℕ}
    (hd : degree ≤ cap) (hb : bits ≤ bitsCap) :
    integerMultiplicityPrefixBits size degree bits ≤ integerMultiplicityPrefixBits size cap
      bitsCap := by
  have hLog : degree.log2 ≤ cap.log2 := by
    by_cases h₀ : degree = 0
    · subst degree
      exact Nat.zero_le _
    · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le h₀).trans hd)
  unfold integerMultiplicityPrefixBits gcdTreeRegisterBits
  apply Nat.mul_le_mul
  · exact Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hLog 1)
  · exact Nat.add_le_add_right (Nat.add_le_add_right
      (remainderNumeratorBits_mono (Nat.add_le_add hb (Nat.mul_le_mul hd hd))) _) _

/-- A fixed padded matrix may be used at any degree and coefficient width below its caps. -/
theorem neffIntegerMultiplicityCapacity_mono {size degree cap bits bitsCap : ℕ}
    (hd : degree ≤ cap) (hb : bits ≤ bitsCap) :
    integerMultiplicityCapacity size degree bits ≤ integerMultiplicityCapacity size cap
      bitsCap := by
  have hSquare := Nat.mul_le_mul hd hd
  have hSmall := Nat.add_le_add hb hSquare
  have hB := integerMultiplicityPrefixBits_mono (size := size) hd hb
  have hRaw := Nat.add_le_add hB hSquare
  have hG : integerSquarefreeGcdBits size degree (integerMultiplicityPrefixBits size degree bits) ≤
      integerSquarefreeGcdBits size cap (integerMultiplicityPrefixBits size cap bitsCap) :=
    remainderNumeratorBits_mono hRaw
  have hN : integerMultiplicityNumeratorBits size degree bits ≤
      integerMultiplicityNumeratorBits size cap bitsCap :=
    remainderDeterminantBits_mono (Nat.add_le_add hB hG)
  have hD := scaleDivisionCapacity_mono (Nat.add_le_add hb hN)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
      (Nat.add_le_add_right hd 1)) (Nat.add_le_add_right hSmall 1))
      (Nat.add_le_add_right (remainderDeterminantBits_mono hSmall) 1)) (Nat.add_le_add_right hB 1))
      (Nat.add_le_add_right hRaw 1)) (Nat.add_le_add_right (remainderDeterminantBits_mono hRaw) 1))
      (Nat.add_le_add_right hG 1)) (Nat.add_le_add_right hN 1)) hD

/-- The shared exponent satisfies every interpolation, residual and rounding side condition. -/
theorem neffJointRootArithmeticBounds (constant power : ℕ) (data : RootApproximationData)
    {layer : ℕ} (hl : layer ≤ data.degree) (d : NeffJointProjectionDegrees)
    (hd : d.Bounded (neffProjectionDegreeCap data.degree)) :
    NeffJointArithmeticBounds constant power data.degree
      (neffJointLayerBits data.degree data.coefficientBits) data.precision layer
      (neffJointRootExponent constant power data.shape) d := by
  apply neffJointArithmeticBounds_of_ge _ hl d hd
  simp only [neffJointRootExponent, neffShapeDegree_code, neffShapeCoefficientBits_code,
    neffShapePrecision_code]
  exact le_max_left _ _

private theorem normalizationCapacity_lt (constant power : ℕ) (data : RootApproximationData) :
    neffJointNormalizationCapacity data.degree data.coefficientBits <
      2 ^ neffJointRootExponent constant power data.shape := by
  apply Nat.size_le.mp
  simp only [neffJointRootExponent, neffShapeDegree_code, neffShapeCoefficientBits_code,
    neffShapePrecision_code]
  exact le_max_right _ _

/-- The first normalization has enough space for any multiplicity, without changing the exponent. -/
theorem neffJointRootMultiplicityCapacity (constant power : ℕ) (data : RootApproximationData) :
    integerMultiplicityCapacity (neffRootMatrixSize data.degree) data.degree data.coefficientBits <
      2 ^ neffJointRootExponent constant power data.shape :=
  (Nat.le_add_right _ _).trans_lt (normalizationCapacity_lt constant power data)

/-- The normalized projection at every padded slot uses the same arithmetic word. -/
theorem neffJointRootProjectionCapacity (constant power : ℕ) (data : RootApproximationData)
    {layer projected : ℕ} (hl : layer ≤ data.degree) (hr : projected ≤ neffProjectionDegreeCap
      data.degree) :
    let bits := neffJointLayerBits data.degree data.coefficientBits
    integerMultiplicityCapacity (neffRootMatrixSize (neffProjectionDegreeCap data.degree)) projected
      (neffCoordinateWidth layer bits) < 2 ^ neffJointRootExponent constant power data.shape := by
  intro bits
  have hW : neffCoordinateWidth layer bits ≤ neffCoordinateWidth data.degree bits := by
    unfold neffCoordinateWidth
    gcongr
  exact (neffIntegerMultiplicityCapacity_mono hr hW).trans_lt
    ((Nat.le_add_left _ _).trans_lt (normalizationCapacity_lt constant power data))

/-- The numerator readout fits because the layer height includes the source height. -/
theorem neffJointRootNumeratorCapacity (constant power : ℕ) (data : RootApproximationData) :
    data.numeratorBits ≤ 2 ^ neffJointRootExponent constant power data.shape := by
  let cap := neffProjectionDegreeCap data.degree
  have hd : (NeffJointProjectionDegrees.atCap cap).Bounded cap := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  have h := (neffJointRootArithmeticBounds constant power data le_rfl (.atCap cap) hd).numeratorBits
  have hBits : data.coefficientBits ≤ neffJointLayerBits data.degree data.coefficientBits :=
    Nat.le_add_right _ _
  exact (Nat.add_le_add_right (Nat.add_le_add_right hBits data.precision) 5).trans h

end RelativizedClasses
