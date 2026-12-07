import SchubertSandwich.SchubertIntersections.Coefficient
import SchubertSandwich.SchubertIntersections.FramedParameters

/-!
# Simultaneous translation of Schubert intersections

Applying the inverse of a fixed first frame identifies an intersection with
that fixed first translate with an ordinary fixed-Schubert intersection. The
bijection preserves the finite count. The exceptional polynomial pulls
back by the same invertible matrix transformation.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Schubert Schubert.FinPermutation

/-- The flag intersection with a prescribed first translating frame. -/
def framedSchubertIntersectionSet {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (ρ : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Set (CoordinateFlag ℂ n) :=
  {P | flagTransport n (ρ⁻¹, P) ∈ schubertSet u ∧
    flagTransport n (gh.1⁻¹, P) ∈ schubertSet v ∧
    flagTransport n (gh.2⁻¹, P) ∈ schubertSet w}

/-- Simultaneous inverse translation identifies the two flag intersections. -/
def framedSchubertIntersectionEquiv {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (ρ : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    schubertIntersectionSet u v w (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2) ≃
      framedSchubertIntersectionSet u v w ρ gh where
  toFun P := ⟨flagTransport n (ρ, P.val), by
    have hp := P.prop
    change P.val ∈ schubertSet u ∧
      flagTransport n ((ρ⁻¹ * gh.1)⁻¹, P.val) ∈ schubertSet v ∧
      flagTransport n ((ρ⁻¹ * gh.2)⁻¹, P.val) ∈ schubertSet w at hp
    refine ⟨?_, ?_, ?_⟩
    · simpa only [flagTransport_inv_mul] using hp.1
    · simpa only [mul_inv_rev, inv_inv, flagTransport_mul] using hp.2.1
    · simpa only [mul_inv_rev, inv_inv, flagTransport_mul] using hp.2.2⟩
  invFun P := ⟨flagTransport n (ρ⁻¹, P.val), by
    have hp := P.prop
    change flagTransport n (ρ⁻¹, P.val) ∈ schubertSet u ∧
      flagTransport n (gh.1⁻¹, P.val) ∈ schubertSet v ∧
      flagTransport n (gh.2⁻¹, P.val) ∈ schubertSet w at hp
    change flagTransport n (ρ⁻¹, P.val) ∈ schubertSet u ∧
      flagTransport n ((ρ⁻¹ * gh.1)⁻¹, flagTransport n (ρ⁻¹, P.val)) ∈ schubertSet v ∧
      flagTransport n ((ρ⁻¹ * gh.2)⁻¹, flagTransport n (ρ⁻¹, P.val)) ∈ schubertSet w
    refine ⟨hp.1, ?_, ?_⟩
    · simpa only [mul_inv_rev, inv_inv, ← flagTransport_mul, mul_assoc,
        mul_inv_cancel, mul_one] using hp.2.1
    · simpa only [mul_inv_rev, inv_inv, ← flagTransport_mul, mul_assoc,
        mul_inv_cancel, mul_one] using hp.2.2⟩
  left_inv P := Subtype.ext (flagTransport_inv_mul ρ P.val)
  right_inv P := Subtype.ext (flagTransport_mul_inv ρ P.val)

/-- The framed and ordinary intersections have exactly the same cardinality. -/
theorem card_framedSchubertIntersectionSet {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (ρ : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Nat.card (framedSchubertIntersectionSet u v w ρ gh) =
      Nat.card (schubertIntersectionSet u v w (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2)) :=
  Nat.card_congr (framedSchubertIntersectionEquiv u v w ρ gh).symm

/-- Every fixed first frame admits a nonzero polynomial certifying the coefficient count. -/
theorem schubertCoefficient_framed_count {n : ℕ}
    (u v w : Equiv.Perm (Fin n)) (hbalanced : length w = length u + length v)
    (ρ : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    ∃ p : MvPolynomial (MatrixPairIndex n) ℂ, p ≠ 0 ∧
      ∀ gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ,
        MvPolynomial.aeval (matrixPairEntries (gh.1.val, gh.2.val)) p ≠ 0 →
          (framedSchubertIntersectionSet (u.trans Fin.revPerm) (v.trans Fin.revPerm) w
            ρ gh).Finite ∧
          Nat.card (framedSchubertIntersectionSet (u.trans Fin.revPerm) (v.trans Fin.revPerm) w
            ρ gh) = schubertCoefficient u v w := by
  obtain ⟨p, hp, hspec⟩ := schubertCoefficient_genericIntersection u v w hbalanced
  refine ⟨leftMultiplyParameterPolynomial (ρ⁻¹).val p,
    leftMultiplyParameterPolynomial_ne_zero ρ⁻¹ hp, fun gh hgh => ?_⟩
  have hnonzero : MvPolynomial.aeval
      (matrixPairEntries ((ρ⁻¹ * gh.1).val, (ρ⁻¹ * gh.2).val)) p ≠ 0 := by
    rwa [leftMultiplyParameterPolynomial.aeval_entries] at hgh
  have h := hspec (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2) hnonzero
  have : Finite (schubertIntersectionSet (u.trans Fin.revPerm) (v.trans Fin.revPerm) w
      (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2)) := h.1.to_subtype
  have : Finite (framedSchubertIntersectionSet (u.trans Fin.revPerm) (v.trans Fin.revPerm) w
      ρ gh) := Finite.of_surjective
    (framedSchubertIntersectionEquiv _ _ _ ρ gh)
    (framedSchubertIntersectionEquiv _ _ _ ρ gh).surjective
  refine ⟨Set.toFinite _, ?_⟩
  rw [card_framedSchubertIntersectionSet]
  exact h.2

end SchubertIntersections
