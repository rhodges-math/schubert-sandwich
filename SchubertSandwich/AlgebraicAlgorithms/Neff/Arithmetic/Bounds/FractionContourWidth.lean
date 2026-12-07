import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.FractionContour
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Panel.Width

/-! # Exact rational widths for every oriented contour side -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

/-- A single denominator-cleared sum fits this width at the common input bound. -/
def gaussianFractionSumBits (count bits : ℕ) : ℕ :=
  count + bits * (count + 1) + 1

/-- Negation preserves the fraction numerator and denominator width bounds. -/
theorem GaussianFraction.fits_neg {x : GaussianFraction} {width : ℕ} (h : x.Fits width) :
    x.neg.Fits width := by
  simpa only [GaussianFraction.Fits, GaussianFraction.neg, Int.natAbs_neg] using h

/-- Exact dyadic geometric samples fit one common bound through the last panel. -/
theorem fractionGeometricRadius_fits (denominator : ℕ) (h : 0 < denominator)
    (precision step : ℕ) :
    (fractionGeometricRadius denominator h precision step).Fits
      (precision + (denominator + 1) * step) := by
  have h₀ : (GaussianFraction.realQuotient 1 (2 ^ precision) (Nat.two_pow_pos _)).Fits
    precision := by
    refine ⟨?_, le_rfl⟩
    change 1 + 0 ≤ 2 ^ precision
    rw [Nat.add_zero]
    exact Nat.two_pow_pos precision
  have h₁ : (GaussianFraction.realQuotient ((denominator : ℤ) + 1) denominator h).Fits
    (denominator + 1) := by
    refine ⟨?_, Nat.le_succ _ |>.trans Nat.lt_two_pow_self.le⟩
    change ((denominator : ℤ) + 1).natAbs + 0 ≤ _
    rw [← Int.natCast_one, ← Int.natCast_add, Int.natAbs_natCast, Nat.add_zero]
    exact Nat.lt_two_pow_self.le
  exact GaussianFraction.fits_mul h₀ (GaussianFraction.fits_pow h₁ step)

/-- One range bound covers both geometric powers and their endpoint ratios. -/
theorem fractionRayParameter_fits (denominator : ℕ) (h : 0 < denominator)
    (precision samples index : ℕ) (hi : index ≤ samples + 1) :
    let B := precision + (denominator + 1) * samples
    (fractionRayParameter denominator h precision samples index).Fits (B + (B + B)) := by
  intro B
  unfold fractionRayParameter
  split
  · exact ⟨by simp [GaussianFraction.ofInt], Nat.two_pow_pos _⟩
  · have he : index - 1 ≤ samples := by omega
    have hb : precision + (denominator + 1) * (index - 1) ≤ B :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ he) _
    exact GaussianFraction.fits_mul
      (GaussianFraction.fits_mono (fractionGeometricRadius_fits denominator h precision
        (index - 1)) hb)
      (GaussianFraction.fits_inv (fractionGeometricRadius_fits denominator h precision samples))

/-- A linear interpolation uses two fraction sums and one scalar product. -/
theorem fractionContourPoint_fits {a b t : GaussianFraction} {aBits bBits tBits : ℕ}
    (ha : a.Fits aBits) (hb : b.Fits bBits) (ht : t.Fits tBits) :
    (fractionContourPoint a b t).Fits (aBits + (tBits + (bBits + aBits + 1)) + 1) :=
  GaussianFraction.fits_add ha (GaussianFraction.fits_mul ht (GaussianFraction.fits_add hb
    (GaussianFraction.fits_neg ha)))

/-- Both oriented vertices have the same bound, regardless of the two sign choices. -/
theorem fractionSplitVertex_fits (right upper : Bool) {center radius slope : GaussianFraction}
    {centerBits radiusBits slopeBits : ℕ} (hc : center.Fits centerBits)
    (hr : radius.Fits radiusBits) (hs : slope.Fits slopeBits) :
    (fractionSplitVertex right upper center radius slope).Fits
      ((centerBits + radiusBits + 1) + (radiusBits + slopeBits) + 1) := by
  have hsign : (if right then radius else radius.neg).Fits radiusBits := by
    cases right
    · exact GaussianFraction.fits_neg hr
    · exact hr
  have hi : (GaussianFraction.ofInt 0 (if upper then 1 else -1)).Fits 0 := by
    cases upper <;> simp [GaussianFraction.Fits, GaussianFraction.ofInt]
  simpa only [fractionSplitVertex, Nat.zero_add] using GaussianFraction.fits_add
    (GaussianFraction.fits_add hc hsign) (GaussianFraction.fits_mul hi (GaussianFraction.fits_mul
      hr hs))

/-- The three side banks use the panel width bound uniformly across their two endpoints. -/
theorem fractionContourPanelSum_fits {p q : GaussianScaledPolynomial} {a b : GaussianFraction}
    {pDegree qDegree pBits qBits vertexBits parameterBits : ℕ}
    (hp : p.numerator.natDegree ≤ pDegree) (hq : q.numerator.natDegree ≤ qDegree)
    (hpf : p.FitsPrefix (pDegree + 1) pBits) (hqf : q.FitsPrefix (qDegree + 1) qBits)
    (ha : a.Fits vertexBits) (hb : b.Fits vertexBits) (count order : ℕ) (t : ℕ → GaussianFraction)
    (ht : ∀ i ≤ count, (t i).Fits parameterBits) :
    let C := vertexBits + (parameterBits + (vertexBits + vertexBits + 1)) + 1
    let B := neffTaylorPanelBits pDegree qDegree order pBits qBits C C
    (fractionContourPanelSum p q a b count pDegree qDegree order t).Fits (gaussianFractionSumBits
      count B) := by
  intro C B
  have hpoint (i : ℕ) (hi : i ≤ count) :
      (fractionContourPoint a b (t i)).Fits C :=
    fractionContourPoint_fits ha hb (ht i hi)
  have hpanel (j : Fin count) :
      (fractionTaylorPanel p q (fractionContourPoint a b (t j.val))
        (fractionContourPoint a b (t (j.val + 1))) pDegree qDegree order).Fits B :=
    fractionTaylorPanel_fits order hp hq hpf hqf (hpoint j.val j.isLt.le)
      (hpoint (j.val + 1) (Nat.succ_le_of_lt j.isLt))
  have H := GaussianFraction.fits_sumBank hpanel
  simpa only [gaussianFractionSumBits, fractionContourPanelSum, Fintype.card_fin] using H

/-- The positive and negative Machin sums obey the same denominator-clearing bound. -/
theorem machinPiFraction_fits (terms t : ℕ) :
    let B := gaussianFractionSumBits (2 ^ t) (9 * (2 * terms + 1) + 4)
    (machinPiFraction terms t).Fits (B + B + 1) := by
  intro B
  have f (base : ℕ) (h : 0 < base) (hb : base ≤ 2 ^ 8) (weight : ℤ)
      (hw : weight.natAbs ≤ 16) :
      (machinFractionSum base h weight terms t).Fits B := by
    have hterm (j : Fin (2 ^ t)) := machinFractionTerm_fits h hb hw terms j.val
    simpa only [B, gaussianFractionSumBits, machinFractionSum, Fintype.card_fin] using
      GaussianFraction.fits_sumBank hterm
  exact GaussianFraction.fits_add (f 5 (by decide) (by decide) 16 (by decide))
    (f 239 (by decide) (by decide) (-4) (by decide))


/-- The bit count for a complete rational moment, including its signed inverse normalization. -/
def neffFractionMomentBits
    (pDegree qDegree order pBits qBits centerBits slopeBits denominator precision samples piTerms
      piDepth : ℕ) :
    ℕ :=
  let R := precision + (denominator + 1) * samples
  let V := centerBits + R + 1 + (R + slopeBits) + 1
  let T := max (R + (R + R)) 4
  let C := V + (T + (V + V + 1)) + 1
  let B := neffTaylorPanelBits pDegree qDegree order pBits qBits C C
  let A := gaussianFractionSumBits (samples + 1) B
  let M := gaussianFractionSumBits 16 B
  let P := gaussianFractionSumBits (2 ^ piDepth) (9 * (2 * piTerms + 1) + 4)
  let N := 1 + (P + P + 1)
  A + M + 1 + A + 1 + (N + N)

/-- The contour, sum, and normalization fit the common word allocation. -/
theorem fractionSplitMoment_fits {p q : GaussianScaledPolynomial} {center slope : GaussianFraction}
    {pDegree qDegree pBits qBits centerBits slopeBits : ℕ}
    (hp : p.numerator.natDegree ≤ pDegree) (hq : q.numerator.natDegree ≤ qDegree)
    (hpf : p.FitsPrefix (pDegree + 1) pBits) (hqf : q.FitsPrefix (qDegree + 1) qBits)
    (hc : center.Fits centerBits) (hs : slope.Fits slopeBits)
    (right : Bool) (denominator : ℕ) (h : 0 < denominator)
    (precision samples order piTerms piDepth : ℕ) :
    (fractionSplitMoment p q right center slope denominator h precision samples
      pDegree qDegree order piTerms piDepth).Fits
      (neffFractionMomentBits pDegree qDegree order pBits qBits centerBits slopeBits denominator
        precision samples piTerms piDepth) := by
  let R := precision + (denominator + 1) * samples
  let V := centerBits + R + 1 + (R + slopeBits) + 1
  let T := max (R + (R + R)) 4
  let radius := fractionGeometricRadius denominator h precision samples
  let left := fractionSplitVertex right (!right) center radius slope
  let last := fractionSplitVertex right right center radius slope
  have hr : radius.Fits R := fractionGeometricRadius_fits denominator h precision samples
  have hp₀ : center.Fits V := GaussianFraction.fits_mono hc (by unfold V; omega)
  have hp₁ : left.Fits V := fractionSplitVertex_fits _ _ hc hr hs
  have hp₂ : last.Fits V := fractionSplitVertex_fits _ _ hc hr hs
  let t := fractionRayParameter denominator h precision samples
  have ht (i : ℕ) (hi : i ≤ samples + 1) : (t i).Fits T :=
    GaussianFraction.fits_mono (fractionRayParameter_fits denominator h precision samples i hi)
      (le_max_left _ _)
  let u := fun i : ℕ => GaussianFraction.realQuotient (i : ℤ) 16 (by decide)
  have hu (i : ℕ) (hi : i ≤ 16) : (u i).Fits T := by
    apply GaussianFraction.fits_mono _ (le_max_right _ _)
    refine ⟨?_, ?_⟩
    · change (i : ℤ).natAbs + 0 ≤ 2 ^ 4
      rw [Int.natAbs_natCast, Nat.add_zero]
      exact hi
    · change 16 ≤ 2 ^ 4
      decide
  have hA := fractionContourPanelSum_fits hp hq hpf hqf hp₀ hp₁ (samples + 1) order t ht
  have hB := fractionContourPanelSum_fits hp hq hpf hqf hp₁ hp₂ 16 order u hu
  have hC := fractionContourPanelSum_fits hp hq hpf hqf hp₀ hp₂ (samples + 1) order t ht
  have h2 : (GaussianFraction.ofInt 0 2).Fits 1 := by
    norm_num [GaussianFraction.Fits, GaussianFraction.ofInt]
  have hN := GaussianFraction.fits_inv (GaussianFraction.fits_mul h2 (machinPiFraction_fits
    piTerms piDepth))
  exact GaussianFraction.fits_mul (GaussianFraction.fits_add (GaussianFraction.fits_add hA hB)
    (GaussianFraction.fits_neg hC)) hN

end PolynomialSystems
