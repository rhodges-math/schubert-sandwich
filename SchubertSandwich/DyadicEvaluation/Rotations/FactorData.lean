import SchubertSandwich.DyadicEvaluation.Rotations.EmbeddedPolarBounds
import SchubertSandwich.DyadicEvaluation.Rotations.PhaseFactorBounds
import SchubertSandwich.DyadicEvaluation.Arithmetic.NatJetTranspose

/-!
# Mixed polar and phase factor streams

A factor selects an adjacent polar block or one terminal diagonal phase and may take its
adjoint. All cases use one real matrix derivative state and one positive integer denominator.
-/

namespace DyadicEvaluation

open RationalRotations

/-- The integer derivative table of a polar or terminal phase factor, optionally adjointed. -/
def rotationFactorNumerator (phase adjoint : Bool) (n active radial angular : ℕ)
    (p : ℤ) (t : ℕ) (pθ : ℤ) (tθ a : ℕ) : NatMatrixJet ℤ :=
  let base := if phase then phaseFactorNumerator n active angular pθ tθ a
    else embeddedPolarNumerator n active radial angular p t pθ tθ a
  if adjoint then natMatrixJetTranspose base else base

/-- The rational derivative table of the same mixed matrix factor. -/
def rotationFactorJet (phase adjoint : Bool) (n active radial angular : ℕ)
    (r θ : ℚ) (a : ℕ) : NatMatrixJet ℚ :=
  let base := if phase then phaseFactorJet n active angular θ a
    else embeddedPolarJet n active radial angular r θ a
  if adjoint then natMatrixJetTranspose base else base

/-- One common integer denominator for every derivative of the selected matrix factor. -/
def rotationFactorDenominator (phase : Bool) (p : ℤ) (t tθ a : ℕ) : ℤ :=
  if phase then (angularDenominator tθ a : ℤ) else polarCommonDenominator p t tθ a

/-- Positive rational input denominators make every mixed factor denominator positive. -/
theorem rotationFactorDenominator_pos (phase : Bool) (p : ℤ) {t tθ : ℕ}
    (ht : 0 < t) (htθ : 0 < tθ) (a : ℕ) : 0 < rotationFactorDenominator phase p t tθ a := by
  cases phase
  · exact polarCommonDenominator_pos p ht htθ a
  · change (0 : ℤ) < (angularDenominator tθ a : ℤ)
    exact_mod_cast angularDenominator_pos htθ a

/-- The common denominator clears a mixed factor and every derivative component. -/
theorem rotationFactorNumerator_quotient (phase adjoint : Bool)
    (n active radial angular : ℕ) (p pθ : ℤ) {t tθ : ℕ}
    (ht : 0 < t) (htθ : 0 < tθ) (a : ℕ) :
    natMatrixJetQuotient
      (rotationFactorNumerator phase adjoint n active radial angular p t pθ tθ a)
      (rotationFactorDenominator phase p t tθ a) =
        rotationFactorJet phase adjoint n active radial angular
          ((p : ℚ) / t) ((pθ : ℚ) / tθ) a := by
  cases phase <;> cases adjoint <;>
    simp only [rotationFactorNumerator, rotationFactorJet, rotationFactorDenominator,
      Bool.false_eq_true, ↓reduceIte, natMatrixJetTranspose_quotient,
      embeddedPolarNumerator_quotient n active radial angular p pθ ht htθ a,
      phaseFactorNumerator_quotient n active angular pθ htθ a]

/-- A common polynomial bit budget for either kind of matrix factor. -/
def rotationFactorBitBudget (a L : ℕ) : ℕ := polarBitBudget a L + angularBitBudget a L

/-- Every integer component of a mixed realified factor has the common polynomial bit budget. -/
theorem rotationFactorNumerator_abs_bound (phase adjoint : Bool)
    (n active radial angular d : ℕ) {p pθ : ℤ} {t tθ L : ℕ}
    (hp : |p| ≤ (2 : ℤ) ^ L) (ht : t ≤ 2 ^ L)
    (hpθ : |pθ| ≤ (2 : ℤ) ^ L) (htθ : tθ ≤ 2 ^ L) (a : ℕ) :
    NatMatrixJetAbsBound (2 * n) d
      (rotationFactorNumerator phase adjoint n active radial angular p t pθ tθ a)
      ((2 : ℤ) ^ rotationFactorBitBudget a L) := by
  have hpole := (embeddedPolarNumerator_abs_bound n active radial angular d hp ht hpθ htθ a).mono
    (pow_le_pow_right₀ (by norm_num)
      (Nat.le_add_right (polarBitBudget a L) (angularBitBudget a L)))
  have hphase := (phaseFactorNumerator_abs_bound n active angular d hpθ htθ a).mono
    (pow_le_pow_right₀ (by norm_num)
      (Nat.le_add_left (angularBitBudget a L) (polarBitBudget a L)))
  cases phase <;> cases adjoint
  · exact hpole
  · exact hpole.transpose
  · exact hphase
  · exact hphase.transpose

/-- The selected factor denominator has the same common polynomial magnitude budget. -/
theorem rotationFactorDenominator_abs_bound (phase : Bool) {p : ℤ} {t tθ L : ℕ}
    (hp : |p| ≤ (2 : ℤ) ^ L) (ht : t ≤ 2 ^ L) (htθ : tθ ≤ 2 ^ L) (a : ℕ) :
    |rotationFactorDenominator phase p t tθ a| ≤ (2 : ℤ) ^ rotationFactorBitBudget a L := by
  cases phase
  · exact (polarCommonDenominator_abs_le hp ht htθ a).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
  · change |(angularDenominator tθ a : ℤ)| ≤ _
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have h : (angularDenominator tθ a : ℤ) ≤ (2 : ℤ) ^ angularBitBudget a L := by
      exact_mod_cast angularDenominator_le htθ a
    exact h.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))

end DyadicEvaluation
