import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Data.Rat.Cast.Defs

/-! # A common integer denominator for all monic rational factors -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

/-- The original leading coefficient clears every monic rational factor. -/
theorem exists_integral_monicFactorMultiple (p : ℤ[X]) {q : ℚ[X]} (hq : q.Monic)
    (hdvd : q ∣ p.map (Int.castRingHom ℚ)) :
    ∃ g : ℤ[X], g.map (Int.castRingHom ℚ) = C (p.leadingCoeff : ℚ) * q := by
  let f := Int.castRingHom ℚ
  have hf : Function.Injective f := Int.cast_injective
  let N : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) q
  let g := N.primPart
  obtain ⟨c, hc, hN⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) q
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hN
  change N.map f = C (f c) * q at hN
  have hNnz : N ≠ 0 := fun h => hq.ne_zero (IsFractionRing.integerNormalization_eq_zero_iff.mp h)
  have hcont : f N.content ≠ 0 := by
    simpa only [map_zero] using hf.ne (Polynomial.content_eq_zero_iff.not.mpr hNnz)
  have hbase : C (f N.content) * g.map f = C (f c) * q := by
    have h := congrArg (Polynomial.map f) N.eq_C_content_mul_primPart
    rw [Polynomial.map_mul, map_C] at h
    exact h.symm.trans hN
  have hlead : f N.content * f g.leadingCoeff = f c := by
    have h := congrArg leadingCoeff hbase
    rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_C,
      leadingCoeff_map_of_injective hf, hq.leadingCoeff, mul_one] at h
    exact h
  have hgmap : g.map f = C (f g.leadingCoeff) * q := by
    apply mul_left_cancel₀ (C_ne_zero.mpr hcont)
    rw [hbase, ← mul_assoc, ← C_mul, hlead]
  have hdvd' : g ∣ p := by
    apply (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast g p
      N.isPrimitive_primPart).mpr
    change g.map f ∣ p.map f
    rw [hgmap]
    have hg : f g.leadingCoeff ≠ 0 := by
      simpa only [map_zero] using hf.ne (leadingCoeff_ne_zero.mpr N.primPart_ne_zero)
    exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hg)).mul_left_dvd.mpr hdvd
  obtain ⟨r, hr⟩ := hdvd'
  refine ⟨C r.leadingCoeff * g, ?_⟩
  change (C r.leadingCoeff * g).map f = C (f p.leadingCoeff) * q
  rw [Polynomial.map_mul, map_C, hgmap, ← mul_assoc, ← C_mul, ← map_mul]
  have h : r.leadingCoeff * g.leadingCoeff = p.leadingCoeff := by rw [hr, leadingCoeff_mul,
    mul_comm]
  rw [h]

end PolynomialSystems
