import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.Scans
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.LocalSigns

/-! # Sign addresses in a packed row of the previous projection table -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-- The active bit precedes the positive and zero flags of every projection column. -/
def sturmProjectionSignAddress (base column bit : ℕ) : ℕ :=
  base + (1 + 2 * column + bit)

/-- Degree and factor circuits use presence followed by positivity. -/
def sturmProjectionSignRoute (base column bit : ℕ) : AddressedGate :=
  if bit = 0 then .neg (sturmProjectionSignAddress base column 1)
  else .copy (sturmProjectionSignAddress base column 0)

/-- The selected projection column contains its two exact stored flags. -/
def SturmProjectionSignAt (read : ℕ → Bool) (base column : ℕ) (sign : SignType) : Prop :=
  read (sturmProjectionSignAddress base column 0) = decide (sign = .pos) ∧
    read (sturmProjectionSignAddress base column 1) = decide (sign = .zero)

/-- The presence bit is true exactly when the projected sign is nonzero. -/
theorem SturmProjectionSignAt.present {read : ℕ → Bool} {base column : ℕ} {sign : SignType}
    (h : SturmProjectionSignAt read base column sign) :
    (sturmProjectionSignRoute base column 0).eval read = decide (sign ≠ .zero) := by
  rw [sturmProjectionSignRoute, ite_eq_left rfl, AddressedGate.eval, h.2]
  cases sign <;> rfl

/-- The positive bit is true exactly when the projected sign is positive. -/
theorem SturmProjectionSignAt.positive {read : ℕ → Bool} {base column : ℕ} {sign : SignType}
    (h : SturmProjectionSignAt read base column sign) :
    (sturmProjectionSignRoute base column 1).eval read = decide (sign = .pos) :=
  h.1

/-- The gate reading one projected sign bit is computable in polynomial time from its base, column
and bit index. -/
theorem sturmProjectionSignRoute_directory {base column bit : List Bool → ℕ}
    (hb : DirectoryNat base) (hc : DirectoryNat column) (hi : DirectoryNat bit) :
    DirectoryGate (fun x => sturmProjectionSignRoute (base x) (column x) (bit x)) := by
  let c := DirectoryNat.constant
  let offset := hb.add ((c 1).add ((c 2).mul hc))
  exact .branch (hi.eq (c 0)) (.neg (offset.add (c 1))) (.copy (offset.add (c 0)))

/-- Each specialized degree branch addresses only its coefficient, pivot, and remainder tests. -/
structure SturmEndpointColumns where
  /-- The sign column for a coefficient of the left numerator. -/
  leftNumerator : ℕ → ℕ
  /-- The sign column for a coefficient of the right numerator. -/
  rightNumerator : ℕ → ℕ
  /-- The sign column for a candidate degree's pivot test. -/
  pivot : ℕ → ℕ
  /-- The sign column for the left leading-coefficient test. -/
  leftLeading : ℕ
  /-- The sign column for the right leading-coefficient test. -/
  rightLeading : ℕ
  /-- The leading-sign test column indexed by three consecutive degrees. -/
  localLeading : ℕ → ℕ → ℕ → ℕ

/-- The symbolic sign test indexed by the three consecutive active degrees. -/
noncomputable def sturmLocalDegreeTest {R : Type*} [CommRing R] (a b : SymbolicSturmRow R)
    (m n u v w : ℕ) : R :=
  ((a.normalizedAt b m n u).neg.remainder (a.normalizedAt b m n v) u v).coefficientSign w

/-- A local correctness condition on the projection registers read by this branch. -/
structure SturmEndpointSignReads {R : Type*} [CommRing R] (f : R →+* ℝ)
    (a b : SymbolicSturmRow R) (m n capacity : ℕ) (columns : SturmEndpointColumns)
    (read : ℕ → Bool) (base : ℕ) : Prop where
  leftNumerator (j : Fin capacity) : SturmProjectionSignAt read base (columns.leftNumerator j.val)
    (SignType.sign (f (a.numerator.coeff j.val)))
  rightNumerator (j : Fin capacity) : SturmProjectionSignAt read base (columns.rightNumerator j.val)
    (SignType.sign (f (b.numerator.coeff j.val)))
  pivot (j : Fin capacity) : SturmProjectionSignAt read base (columns.pivot j.val)
    (SignType.sign (f (a.pivotTest b m n j.val)))
  leftLeading : SturmProjectionSignAt read base columns.leftLeading (SignType.sign (f
    (a.coefficientSign m)))
  rightLeading : SturmProjectionSignAt read base columns.rightLeading (SignType.sign (f
    (b.coefficientSign n)))
  localLeading (u v w : Fin capacity) : SturmProjectionSignAt read base
    (columns.localLeading u.val v.val w.val) (SignType.sign (f (sturmLocalDegreeTest a b m n
      u.val v.val w.val)))

end RelativizedClasses
