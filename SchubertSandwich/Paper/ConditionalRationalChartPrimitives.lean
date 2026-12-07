import SchubertSandwich.Paper.ConditionalRationalExpressions
import SchubertSandwich.Paper.ConditionalTargetSemicircles
import SchubertSandwich.CompactIncidence.IncidenceMap

/-! # Rational wire expressions for phases and radial factors -/

noncomputable section

namespace Sandwich

open CompactIncidence RationalRotations

/-- The two phase expressions use the sign of the semicircle and the common positive denominator. -/
def phaseWireExpr {ι : Type*} (negative : Bool) (x : ι) : RationalWireExpr ι × RationalWireExpr ι :=
  let u := RationalWireExpr.wire x
  let sq := RationalWireExpr.mul u u
  let denominator := RationalWireExpr.add (.literal 1) sq
  let sign := RationalWireExpr.literal (if negative then -1 else 1)
  (.mul sign (.div (.sub (.literal 1) sq) denominator),
    .mul sign (.div (.mul (.literal 2) u) denominator))

/-- The phase expressions evaluate to the entries of the rational semicircle. -/
theorem phaseWireExpr_value {ι : Type*} (negative : Bool) (x : ι) (values : ι → ℝ) :
    ((phaseWireExpr negative x).1.eval values, (phaseWireExpr negative x).2.eval values) =
      rationalSemicircle negative (values x) := by
  cases negative <;> simp [phaseWireExpr, RationalWireExpr.eval, rationalSemicircle, pow_two]

/-- The fixed phase expressions have positive denominators and constant-size rational literals. -/
theorem phaseWireExpr_valid {ι : Type*} (negative : Bool) (x : ι) (D : Set (ι → ℝ)) :
    (phaseWireExpr negative x).1.Valid D 4 ∧ (phaseWireExpr negative x).2.Valid D 4 := by
  have hp : ∀ y ∈ D, 0 < 1 + y x * y x := fun y _ => by nlinarith [sq_nonneg (y x)]
  have h₂ : Nat.size 2 < 4 := by decide
  cases negative <;>
    simpa [phaseWireExpr, RationalWireExpr.Valid, RationalWireExpr.eval, h₂] using hp

/-- The two phase expressions use at most ten gates apiece. -/
theorem phaseWireExpr_gates {ι : Type*} (negative : Bool) (x : ι) :
    (phaseWireExpr negative x).1.gates ≤ 10 ∧ (phaseWireExpr negative x).2.gates ≤ 10 := by
  simp [phaseWireExpr, RationalWireExpr.gates]

/-- The radial factors share the denominator one plus the squared radius. -/
def radialWireExpr {ι : Type*} (r : ι) : RationalWireExpr ι × RationalWireExpr ι :=
  let x := RationalWireExpr.wire r
  let sq := RationalWireExpr.mul x x
  let den := RationalWireExpr.add (.literal 1) sq
  (.div (.sub (.literal 1) sq) den, .div (.mul (.literal 2) x) den)

/-- These are exactly the radial factors of the disk rotation block. -/
theorem radialWireExpr_value {ι : Type*} (r : ι) (values : ι → ℝ) :
    ((radialWireExpr r).1.eval values, (radialWireExpr r).2.eval values) =
      (radialA (values r), radialU (values r)) := by
  simp [radialWireExpr, RationalWireExpr.eval, radialA, radialU, pow_two]

/-- The radial expressions have positive denominators and constant-size rational literals. -/
theorem radialWireExpr_valid {ι : Type*} (r : ι) (D : Set (ι → ℝ)) :
    (radialWireExpr r).1.Valid D 4 ∧ (radialWireExpr r).2.Valid D 4 := by
  have hp : ∀ y ∈ D, 0 < 1 + y r * y r := fun y _ => by nlinarith [sq_nonneg (y r)]
  have h₂ : Nat.size 2 < 4 := by decide
  simpa [radialWireExpr, RationalWireExpr.Valid, RationalWireExpr.eval, h₂] using hp

/-- The two radial expressions use at most eight gates apiece. -/
theorem radialWireExpr_gates {ι : Type*} (r : ι) :
    (radialWireExpr r).1.gates ≤ 8 ∧ (radialWireExpr r).2.gates ≤ 8 := by
  simp [radialWireExpr, RationalWireExpr.gates]

end Sandwich
