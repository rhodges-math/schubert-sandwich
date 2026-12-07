import SchubertSandwich.CompactIncidence.PolarParameterSpace

/-! # Dyadic coordinates on the polar source -/

noncomputable section

namespace CompactIncidence

/-- A real dyadic number has an integral numerator and a power-of-two denominator. -/
def IsDyadicReal (t : ℝ) : Prop := ∃ p : ℤ, ∃ b : ℕ, t = (p : ℝ) / (2 : ℝ) ^ b

/-- A polar point is dyadic when all radii and normalized phase representatives are dyadic. -/
def IsDyadicPolarPoint {n : ℕ} (words : IncidenceWords n) (ω : PolarParameterSpace words) : Prop :=
  ∀ i, IsDyadicReal (normalizedPolarLift words ω i)

/-- Finite binary coordinates can share one power-of-two denominator. -/
theorem dyadicPolarPoint_spec {n : ℕ} (words : IncidenceWords n)
    (ω : PolarParameterSpace words) :
    IsDyadicPolarPoint words ω ↔
      ∃ (b : ℕ) (p : Fin words.dimension → ℤ),
        ∀ i, normalizedPolarLift words ω i = (p i : ℝ) / (2 : ℝ) ^ b := by
  constructor
  · intro h
    choose p b h using h
    let B := Finset.univ.sup b
    refine ⟨B, fun i => p i * (2 : ℤ) ^ (B - b i), ?_⟩
    intro i
    have hi : b i ≤ B := Finset.le_sup (f := b) (Finset.mem_univ i)
    have hpow : (2 : ℝ) ^ B = (2 : ℝ) ^ b i * (2 : ℝ) ^ (B - b i) := by
      rw [← pow_add, Nat.add_sub_of_le hi]
    rw [h i, hpow, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    field_simp
  · rintro ⟨b, p, hp⟩ i
    exact ⟨p i, b, hp i⟩

end CompactIncidence
