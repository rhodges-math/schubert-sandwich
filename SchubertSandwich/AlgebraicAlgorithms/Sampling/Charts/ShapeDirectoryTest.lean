import SchubertSandwich.AlgebraicAlgorithms.Algebra.Readout.OrdinalProductRead
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.OrdinalDirectory

/-! # Compact indexed reads of sampling projection tests -/

namespace PolynomialSystems

open FiniteOrdinal

/-- Test targets are the derivative, the denominator, and the input tests in order. -/
def samplingTargetOrdinal (m : ℕ) : FiniteOrdinal (SamplingTestTarget m) :=
  option (option (fin m))

/-- The fields of the three projection-test alternatives. Unused fields are zero. -/
structure SamplingProjectionFields where
  /-- The parameter, test, or Gram coefficient tag. -/
  tag : ℕ
  /-- The ordinal of the selected derivative, denominator, or input test. -/
  target : ℕ
  /-- The first index of a Gram coefficient address. -/
  orderA : ℕ
  /-- The second index of a Gram coefficient address. -/
  orderB : ℕ
  /-- The exponent of the addressed coefficient. -/
  coefficient : ℕ

/-- Relative addresses within the three projection-test alternatives. -/
def readSamplingProjectionFields (m n d address : ℕ) : SamplingProjectionFields :=
  let D := sampleFactorBound n d
  let B := sampleTestDegreeBound n d
  let testSize := (m + 2) * (B + 1)
  let offset := address - (D + 1)
  if address < D + 1 then ⟨0, 0, 0, 0, address⟩
  else if offset < testSize then ⟨1, offset / (B + 1), 0, 0, offset % (B + 1)⟩
  else
    let g := offset - testSize
    let tailB := D + B + 1
    let tailA := (B + 1) * tailB
    let tailTarget := (D + 1) * tailA
    let a := g % tailTarget
    let b := a % tailA
    ⟨2, g / tailTarget, a / tailA, b / tailB, b % tailB⟩

/-- Encode the coefficient address by its family tag, test, Gram indices and exponent. -/
def SamplingProjectionAddress.fields {m n d : ℕ} :
    SamplingProjectionAddress m n d → SamplingProjectionFields
  | .parameterCoeff j => ⟨0, 0, 0, 0, j.val⟩
  | .testCoeff i j => ⟨1, ((samplingTargetOrdinal m).index i).val, 0, 0, j.val⟩
  | .gramCoeff i a b j => ⟨2, ((samplingTargetOrdinal m).index i).val, a.val, b.val, j.val⟩

/-- Separate the address algebra from the two interval tests. -/
theorem readSamplingProjectionFields_index {m n d : ℕ} (s : SamplingProjectionAddress m n d) :
    readSamplingProjectionFields m n d ((samplingProjectionAddressOrdinal m n d).index s).val =
      s.fields := by
  let D := sampleFactorBound n d
  let B := sampleTestDegreeBound n d
  let A := samplingTargetOrdinal m
  let T := A.prod (fin (B + 1))
  let G := A.prod ((fin (D + 1)).prod ((fin (B + 1)).prod (fin (D + B + 1))))
  cases s with
  | parameterCoeff j =>
    have h : ((samplingProjectionAddressOrdinal m n d).index (.parameterCoeff j)).val = j.val :=
      rfl
    rw [h]
    exact ite_eq_left j.isLt
  | testCoeff i j =>
    let k := (T.index (i, j)).val
    have h : ((samplingProjectionAddressOrdinal m n d).index (.testCoeff i j)).val =
        (D + 1) + k := rfl
    have hk : k < (m + 2) * (B + 1) := (T.index (i, j)).isLt
    have hno : ¬ (D + 1) + k < D + 1 := by omega
    rw [h]
    simp only [readSamplingProjectionFields]
    change (if (D + 1) + k < D + 1 then _ else
      if (D + 1) + k - (D + 1) < (m + 2) * (B + 1) then _ else _) = _
    rw [ite_eq_right hno, Nat.add_sub_cancel_left, ite_eq_left hk]
    congr 1
    · exact prod_index_div_apply A (fin (B + 1)) i j
    · exact prod_index_mod_apply A (fin (B + 1)) i j
  | gramCoeff i a b j =>
    let k := (G.index (i, a, b, j)).val
    let testSize := (m + 2) * (B + 1)
    have h : ((samplingProjectionAddressOrdinal m n d).index (.gramCoeff i a b j)).val =
        (D + 1) + (testSize + k) := rfl
    have hno : ¬ (D + 1) + (testSize + k) < D + 1 := by omega
    have hnot : ¬ testSize + k < testSize := by omega
    rw [h]
    simp only [readSamplingProjectionFields]
    change (if (D + 1) + (testSize + k) < D + 1 then _ else
      if (D + 1) + (testSize + k) - (D + 1) < testSize then _ else _) = _
    rw [ite_eq_right hno, Nat.add_sub_cancel_left, ite_eq_right hnot, Nat.add_sub_cancel_left]
    let F := fin (D + B + 1)
    let C := fin (B + 1)
    let L := fin (D + 1)
    let tailA := C.prod F
    let tailTarget := L.prod tailA
    let u := k % tailTarget.size
    let v := u % tailA.size
    change SamplingProjectionFields.mk 2 (k / tailTarget.size) (u / tailA.size)
      (v / F.size) (v % F.size) = _
    have ht : k / tailTarget.size = (A.index i).val :=
      prod_index_div_apply A tailTarget i (a, b, j)
    have hu : u = (tailTarget.index (a, b, j)).val :=
      prod_index_mod_apply A tailTarget i (a, b, j)
    have ha : u / tailA.size = a.val := by
      rw [hu]
      exact prod_index_div_apply L tailA a (b, j)
    have hv : v = (tailA.index (b, j)).val := by
      change u % tailA.size = _
      rw [hu]
      exact prod_index_mod_apply L tailA a (b, j)
    rw [ht, ha, hv, prod_index_div_apply C F b j, prod_index_mod_apply C F b j]
    rfl

end PolynomialSystems
