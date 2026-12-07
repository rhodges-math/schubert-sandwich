import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Basic.Sign.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Polynomial
import SchubertSandwich.PolynomialSystems.Elimination.CauchyRootBound

/-! # Sampling every univariate sign cell

The zeros of the product sample all zero cells. Between two consecutive
zeros there is a zero of its derivative. The two exterior cells are
sampled at the rational Cauchy endpoints.
-/

namespace PolynomialSystems

open Set Polynomial SignType
open scoped Interval

private theorem sign_eval_eq_of_no_root_between (p : Polynomial ℝ) {x y : ℝ}
    (hn : ∀ t ∈ [[x, y]], ¬p.IsRoot t) : sign (p.eval x) = sign (p.eval y) := by
  have hx : p.eval x ≠ 0 := hn x left_mem_uIcc
  have hy : p.eval y ≠ 0 := hn y right_mem_uIcc
  have hcross : ¬0 ∈ [[p.eval x, p.eval y]] := by
    intro h
    obtain ⟨t, ht, heq⟩ := intermediate_value_uIcc p.continuous.continuousOn h
    exact hn t ht heq
  rcases lt_or_gt_of_ne hx with hxl | hxr <;> rcases lt_or_gt_of_ne hy with hyl | hyr
  · rw [sign_neg hxl, sign_neg hyl]
  · exact (hcross (by rw [uIcc_of_le (hxl.le.trans hyr.le)]; exact ⟨hxl.le, hyr.le⟩)).elim
  · exact (hcross (by rw [uIcc_of_ge (hyl.le.trans hxr.le)]; exact ⟨hyl.le, hxr.le⟩)).elim
  · rw [sign_pos hxr, sign_pos hyr]

/-- A polynomial whose roots sample the signs of every factor of `p`. -/
noncomputable def signSamplingPolynomial (p : Polynomial ℝ) : Polynomial ℝ :=
  p * p.derivative * (X - C (cauchyRootBound p)) * (X + C (cauchyRootBound p))

/-- The sample polynomial is nonzero in the nonconstant case. -/
theorem signSamplingPolynomial_ne_zero {p : Polynomial ℝ} (hp : 0 < p.natDegree) :
    signSamplingPolynomial p ≠ 0 := by
  have hp₀ : p ≠ 0 := by rintro rfl; simp at hp
  have hder : p.derivative ≠ 0 := derivative_ne_zero.mpr hp.ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hp₀ hder) (X_sub_C_ne_zero _)) (X_add_C_ne_zero _)

/-- Every sign vector of the factors is realized at a root of the sample
polynomial used in the BKR refinement. -/
theorem exists_sign_sample_of_dvd {ι : Type*} (p : Polynomial ℝ) (hp : p ≠ 0)
    (f : ι → Polynomial ℝ) (hf : ∀ i, f i ∣ p) (x : ℝ) :
    ∃ y : ℝ, (signSamplingPolynomial p).IsRoot y ∧
      ∀ i, sign ((f i).eval y) = sign ((f i).eval x) := by
  let h := cauchyRootBound p
  have hbound {z : ℝ} (hz : p.IsRoot z) : -h < z ∧ z < h :=
    abs_lt.mp (abs_lt_cauchyRootBound_of_isRoot hp hz)
  have hsample {y : ℝ} (hy : (signSamplingPolynomial p).IsRoot y)
      (hcell : ∀ t ∈ [[y, x]], ¬p.IsRoot t) :
      ∃ y : ℝ, (signSamplingPolynomial p).IsRoot y ∧
        ∀ i, sign ((f i).eval y) = sign ((f i).eval x) := by
    refine ⟨y, hy, fun i => sign_eval_eq_of_no_root_between (f i) ?_⟩
    intro t ht hroot
    apply hcell t ht
    obtain ⟨g, hg⟩ := hf i
    simp [IsRoot, hg, hroot.eq_zero]
  by_cases hx : p.IsRoot x
  · refine ⟨x, ?_, fun _ => rfl⟩
    simp [signSamplingPolynomial, IsRoot, hx.eq_zero]
  let L := {z | p.IsRoot z} ∩ Iio x
  let R := {z | p.IsRoot z} ∩ Ioi x
  have hfinit := finite_setOfPred_isRoot hp
  by_cases hL : L.Nonempty
  · by_cases hR : R.Nonempty
    · obtain ⟨a, ha, haMax⟩ := (hfinit.inter_of_left (Iio x)).isCompact.exists_isGreatest hL
      obtain ⟨b, hb, hbMin⟩ := (hfinit.inter_of_left (Ioi x)).isCompact.exists_isLeast hR
      have haLt : a < x := ha.2
      have hbGt : x < b := hb.2
      have hab := haLt.trans hbGt
      obtain ⟨y, hy, hdy⟩ := exists_hasDerivAt_eq_slope (fun t => p.eval t)
        (fun t => p.derivative.eval t) hab p.continuous.continuousOn (fun t _ => p.hasDerivAt t)
      apply hsample (y := y)
      · simp [signSamplingPolynomial, IsRoot, hdy, ha.1.eq_zero, hb.1.eq_zero]
      · intro t ht hroot
        have ht' : t ∈ Ioo a b := by
          change min y x ≤ t ∧ t ≤ max y x at ht
          exact ⟨(lt_min hy.1 haLt).trans_le ht.1, ht.2.trans_lt (max_lt hy.2 hbGt)⟩
        rcases lt_trichotomy t x with hlt | heq | hgt
        · exact (not_le_of_gt ht'.1) (haMax ⟨hroot, hlt⟩)
        · exact hx (heq ▸ hroot)
        · exact (not_le_of_gt ht'.2) (hbMin ⟨hroot, hgt⟩)
    · apply hsample (y := h)
      · simp [signSamplingPolynomial, IsRoot, h]
      · intro t ht hroot
        change min h x ≤ t ∧ t ≤ max h x at ht
        have htx : x ≤ t := by
          rcases le_total x h with hxh | hhx
          · simpa [min_eq_right hxh] using ht.1
          · have hht : h ≤ t := by simpa [min_eq_left hhx] using ht.1
            exact (not_le_of_gt (hbound hroot).2 hht).elim
        have hxt : x < t := lt_of_le_of_ne htx (fun hh => hx (hh.symm ▸ hroot))
        exact hR ⟨t, hroot, hxt⟩
  · apply hsample (y := -h)
    · simp [signSamplingPolynomial, IsRoot, h]
    · intro t ht hroot
      change min (-h) x ≤ t ∧ t ≤ max (-h) x at ht
      have htx : t ≤ x := by
        rcases le_total (-h) x with hhx | hxh
        · simpa [max_eq_right hhx] using ht.2
        · have hth : t ≤ -h := by simpa [max_eq_left hxh] using ht.2
          exact (not_le_of_gt (hbound hroot).1 hth).elim
      have hxt : t < x := lt_of_le_of_ne htx (fun hh => hx (hh ▸ hroot))
      exact hL ⟨t, hroot, hxt⟩

end PolynomialSystems
