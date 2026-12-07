import SchubertSandwich.Paper.CompressionSlabNormal
import SchubertSandwich.CubeCovers.DiscrepancyIntervals

/-! # Exact homogeneous discrepancy transport

A positive row multiplier and the common coordinate denominator preserve the complete slab
and ambient-box inequalities. The least absolute-maximal pivot is unchanged as well.
-/

namespace Sandwich

open CubeCovers Matrix

/-- Positive homogeneous row clearing preserves the unique first absolute-maximal pivot. -/
theorem compressionSlab_firstAbsMax_iff {d : ℕ} (v : Fin d → ℤ) (w : Fin d → ℚ)
    (c : ℚ) (hc : 0 < c) (hrow : ∀ i, (v i : ℚ) = c * w i) (j : Fin d) :
    IsFirstAbsMax v j ↔ IsFirstAbsMax w j := by
  have hcmp (i k : Fin d) : |v i| ≤ |v k| ↔ |w i| ≤ |w k| := by
    have hcast : |v i| ≤ |v k| ↔ |(v i : ℚ)| ≤ |(v k : ℚ)| := by exact_mod_cast Iff.rfl
    rw [hcast, hrow i, hrow k, abs_mul, abs_mul, abs_of_pos hc,
      mul_le_mul_iff_right₀ hc]
  constructor
  · rintro ⟨hmax, hfirst⟩
    refine ⟨fun i => (hcmp i j).mp (hmax i), ?_⟩
    intro k hk
    exact hfirst k (fun i => (hcmp i k).mpr (hk i))
  · rintro ⟨hmax, hfirst⟩
    refine ⟨fun i => (hcmp i j).mpr (hmax i), ?_⟩
    intro k hk
    exact hfirst k (fun i => (hcmp i k).mp (hk i))

/-- The integer ambient and row comparisons are exactly the rational descriptor membership test. -/
theorem compressionSlab_contains_iff_region {d : ℕ}
    (S : DiscrepancySlab ℤ d) (Q : DiscrepancySlab ℚ d) (D : ℤ) (c : ℚ)
    (hD : 0 < D) (hc : 0 < c)
    (hrow : ∀ i, (S.row i : ℚ) = c * Q.row i)
    (hlower : (S.lower : ℚ) = c * D * Q.lower)
    (hupper : (S.upper : ℚ) = c * D * Q.upper)
    (hradius : (S.radius : ℚ) = (D : ℚ) * Q.radius)
    (f : Fin d → ℚ) (V T : Fin d → ℤ) (hf : ∀ i, f i = (V i : ℚ) / (D : ℚ)) :
    ((∀ i, |T i - V i| ≤ S.radius) ∧
      S.lower ≤ S.row ⬝ᵥ (T - V) ∧ S.row ⬝ᵥ (T - V) ≤ S.upper) ↔
      (fun i => (T i : ℚ) / (D : ℚ)) ∈ Q.region f := by
  have hDQ : (0 : ℚ) < D := by exact_mod_cast hD
  have hscale : 0 < c * (D : ℚ) := mul_pos hc hDQ
  have hdelta i : (T i : ℚ) / D - f i = ((T i - V i : ℤ) : ℚ) / D := by
    rw [hf i, Int.cast_sub, sub_div]
  have hcoord (i : Fin d) : |T i - V i| ≤ S.radius ↔
      |(T i : ℚ) / D - f i| ≤ Q.radius := by
    rw [hdelta i, abs_div, abs_of_pos hDQ, div_le_iff₀ hDQ]
    constructor
    · intro hi
      have hcast : ((|T i - V i| : ℤ) : ℚ) ≤ (S.radius : ℚ) := by exact_mod_cast hi
      rw [hradius, Int.cast_abs] at hcast
      simpa only [mul_comm] using hcast
    · intro hi
      have hcast : ((|T i - V i| : ℤ) : ℚ) ≤ (S.radius : ℚ) := by
        rw [Int.cast_abs, hradius]
        simpa only [mul_comm] using hi
      exact_mod_cast hcast
  have hdot : ((S.row ⬝ᵥ (T - V) : ℤ) : ℚ) =
      c * D * (Q.row ⬝ᵥ ((fun i => (T i : ℚ) / D) - f)) := by
    simp only [dotProduct, Pi.sub_apply, Int.cast_sum, Int.cast_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hrow i, hdelta i]
    field_simp
  have hband : (S.lower ≤ S.row ⬝ᵥ (T - V) ∧ S.row ⬝ᵥ (T - V) ≤ S.upper) ↔
      (Q.lower ≤ Q.row ⬝ᵥ ((fun i => (T i : ℚ) / D) - f) ∧
        Q.row ⬝ᵥ ((fun i => (T i : ℚ) / D) - f) ≤ Q.upper) := by
    constructor
    · rintro ⟨hl, hu⟩
      have hlQ : (S.lower : ℚ) ≤ ((S.row ⬝ᵥ (T - V) : ℤ) : ℚ) := by exact_mod_cast hl
      have huQ : ((S.row ⬝ᵥ (T - V) : ℤ) : ℚ) ≤ (S.upper : ℚ) := by exact_mod_cast hu
      rw [hlower, hdot] at hlQ
      rw [hupper, hdot] at huQ
      exact ⟨(mul_le_mul_iff_right₀ hscale).mp hlQ, (mul_le_mul_iff_right₀ hscale).mp huQ⟩
    · rintro ⟨hl, hu⟩
      have hlQ := mul_le_mul_of_nonneg_left hl hscale.le
      have huQ := mul_le_mul_of_nonneg_left hu hscale.le
      rw [← hlower, ← hdot] at hlQ
      rw [← hupper, ← hdot] at huQ
      exact ⟨by exact_mod_cast hlQ, by exact_mod_cast huQ⟩
  change ((∀ i, |T i - V i| ≤ S.radius) ∧ _) ↔
    ((∀ i, |(T i : ℚ) / D - f i| ≤ Q.radius) ∧ _)
  exact and_congr (forall_congr' hcoord) hband

end Sandwich
