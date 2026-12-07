import SchubertSandwich.DyadicEvaluation.Rotations.GlobalPolarData

/-!
# Sparse global angular derivative tables

A terminal phase depends on one global source coordinate. Its unary sine and cosine jets
therefore insert one active first derivative and one active mixed second derivative.
-/

namespace DyadicEvaluation

open RationalRotations

/-- A single active global direction selects the unique unary local direction. -/
def singleDirectionLookup (active i : ℕ) : Option Unit := if i = active then some () else none

/-- Rational phase derivatives inserted into one global source coordinate. -/
def globalAngularJet (isSin : Bool) (θ : ℚ) (a active : ℕ) : SecondJet ℕ ℚ :=
  sparseJet (singleDirectionLookup active) (if isSin then angularSinJet θ a else angularCosJet θ a)

/-- Integer phase numerator derivatives inserted into one global source coordinate. -/
def globalAngularNumeratorJet (isSin : Bool) (p : ℤ) (t a active : ℕ) : SecondJet ℕ ℤ :=
  sparseJet (singleDirectionLookup active) (angularNumeratorJet isSin p t a)

/-- The unary common angular denominator also clears the sparse global derivative array. -/
theorem globalAngularNumeratorJet_div (isSin : Bool) (p : ℤ) {t : ℕ} (ht : 0 < t)
    (a active : ℕ) :
    (globalAngularNumeratorJet isSin p t a active).map
      (fun v : ℤ => (v : ℚ) / angularDenominator t a) =
        globalAngularJet isSin ((p : ℚ) / t) a active := by
  unfold globalAngularNumeratorJet globalAngularJet
  rw [sparseJet_map _ (by simp only [Int.cast_zero, zero_div])]
  rw [angularNumeratorJet_div_denominator isSin p ht a]

/-- Sparse global phase derivatives retain the unary integer magnitude budget. -/
theorem globalAngularNumeratorJet_abs_bound (isSin : Bool) {p : ℤ} {t L : ℕ}
    (hp : |p| ≤ (2 : ℤ) ^ L) (ht : t ≤ 2 ^ L) (a active : ℕ) :
    JetAbsBound (globalAngularNumeratorJet isSin p t a active)
      ((2 : ℤ) ^ angularBitBudget a L) := by
  have h : JetAbsBound (angularNumeratorJet isSin p t a) ((2 : ℤ) ^ angularBitBudget a L) :=
    angularNumeratorJet_abs_le isSin hp ht a
  exact h.sparse (singleDirectionLookup active)

end DyadicEvaluation
