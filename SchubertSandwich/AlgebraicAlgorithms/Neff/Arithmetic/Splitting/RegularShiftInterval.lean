
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Contours.HorizontalVariation
import SchubertSandwich.AlgebraicAlgorithms.Neff.Roots.SturmOscillation
import SchubertSandwich.AlgebraicAlgorithms.Neff.Roots.SturmCount

/-! # Perturbing endpoints of a horizontal Sturm interval -/

namespace PolynomialSystems

open Complex Filter Polynomial Finset
open scoped Polynomial Topology

/-- Near a nonvanishing point the adjusted angle controls a one-step change of variation. -/
theorem eventually_sturmVariation_within_one {u v : ℝ[X]} {z : ℝ → ℂ} {x : ℝ}
    (hcont : ContinuousAt z x) (hz : z x ≠ 0)
    (hre : ∀ t, (z t).re = u.eval t) (him : ∀ t, (z t).im = v.eval t) :
    ∀ᶠ y in 𝓝 x,
      sturmVariation u (neffSturmSecond u v) y ≤ sturmVariation u (neffSturmSecond u v) x + 1 ∧
      sturmVariation u (neffSturmSecond u v) x ≤ sturmVariation u (neffSturmSecond u v) y + 1 := by
  let q := neffSturmSecond u v
  let phase := sturmPhase u q z
  have hphase : ContinuousAt phase x := continuousAt_sturmPhase_coordinates hcont hz hre him
  have hball : ∀ᶠ y in 𝓝 x, phase y ∈ Metric.ball (phase x) (Real.pi / 2) :=
    hphase (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [hball] with y hy
  have hclose := abs_lt.mp (show |phase y - phase x| < Real.pi / 2 from
    by simpa only [Metric.mem_ball, Real.dist_eq] using hy)
  have hx := abs_le.mp (abs_argModPi_le_pi_div_two (z x))
  have hy := abs_le.mp (abs_argModPi_le_pi_div_two (z y))
  dsimp only [phase, sturmPhase] at hclose
  have hupper : (sturmVariation u q y : ℝ) - sturmVariation u q x < 2 := by
    apply (mul_lt_mul_iff_of_pos_left Real.pi_pos).mp
    linarith [Real.pi_pos]
  have hlower : (sturmVariation u q x : ℝ) - sturmVariation u q y < 2 := by
    apply (mul_lt_mul_iff_of_pos_left Real.pi_pos).mp
    linarith [Real.pi_pos]
  have h1 : (sturmVariation u q y : ℤ) - sturmVariation u q x < 2 := by exact_mod_cast hupper
  have h2 : (sturmVariation u q x : ℤ) - sturmVariation u q y < 2 := by exact_mod_cast hlower
  change sturmVariation u q y ≤ sturmVariation u q x + 1 ∧
    sturmVariation u q x ≤ sturmVariation u q y + 1
  omega

private theorem eventually_nearby_regular {u v : ℝ[X]} {z : ℝ → ℂ} {x : ℝ}
    (hcont : ContinuousAt z x) (hz : z x ≠ 0)
    (hre : ∀ t, (z t).re = u.eval t) (him : ∀ t, (z t).im = v.eval t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[≠] x, |y - x| < ε ∧
      (∀ f ∈ sturmSeq u (neffSturmSecond u v), f.eval y ≠ 0) ∧
      sturmVariation u (neffSturmSecond u v) y ≤ sturmVariation u (neffSturmSecond u v) x + 1 ∧
      sturmVariation u (neffSturmSecond u v) x ≤ sturmVariation u (neffSturmSecond u v) y + 1 := by
  classical
  let chain := sturmSeq u (neffSturmSecond u v)
  let chainRoots := chain.toFinset.biUnion fun f => f.roots.toFinset
  have hclose : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball x ε := Metric.ball_mem_nhds _ hε
  filter_upwards [hclose.filter_mono nhdsWithin_le_nhds, eventually_avoid_finset chainRoots x,
    (eventually_sturmVariation_within_one hcont hz hre him).filter_mono nhdsWithin_le_nhds]
    with y hy hreg hvis
  refine ⟨by simpa only [Metric.mem_ball, Real.dist_eq] using hy, ?_, hvis⟩
  intro f hf hzero
  exact hreg (Finset.mem_biUnion.mpr ⟨f, List.mem_toFinset.mpr hf,
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (ne_zero_of_mem_sturmSeq hf)).mpr hzero)⟩)

/-- The strict variation margin allows regular endpoints to be chosen inside the
original interval while retaining the quotient-root conclusion. -/
theorem exists_linear_sturm_quotient_of_margin {u v : ℝ[X]} (hu : u ≠ 0)
    (hdeg : (neffSturmSecond u v).natDegree < u.natDegree)
    {z : ℝ → ℂ} (hcont : Continuous z) (hre : ∀ t, (z t).re = u.eval t)
    (him : ∀ t, (z t).im = v.eval t) {a b : ℝ} (hab : a < b) (ha : z a ≠ 0) (hb : z b ≠ 0)
    (hvar : u.natDegree + 5 <
      2 * (sturmVariation u (neffSturmSecond u v) a - sturmVariation u (neffSturmSecond u v) b)) :
    ∃ (pre tail : List ℝ[X]) (f g k : ℝ[X]),
      sturmSeq u (neffSturmSecond u v) = pre ++ f :: g :: k :: tail ∧
        f.natDegree = g.natDegree + 1 ∧ ∃ x ∈ Set.Ioo a b, (f / g).IsRoot x := by
  let ε := (b - a) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hleft := (eventually_nearby_regular hcont.continuousAt ha hre him hε).filter_mono
    (nhdsWithin_mono a (show Set.Ioi a ⊆ ({a} : Set ℝ)ᶜ from fun _ hx => by
      simpa using (Set.mem_Ioi.mp hx).ne'))
  have hright := (eventually_nearby_regular hcont.continuousAt hb hre him hε).filter_mono
    (nhdsWithin_mono b (show Set.Iio b ⊆ ({b} : Set ℝ)ᶜ from fun _ hx => by
      simpa using (Set.mem_Iio.mp hx).ne))
  have hleftSide : ∀ᶠ t in 𝓝[Set.Ioi a] a, t ∈ Set.Ioi a := self_mem_nhdsWithin
  have hrightSide : ∀ᶠ t in 𝓝[Set.Iio b] b, t ∈ Set.Iio b := self_mem_nhdsWithin
  obtain ⟨a', ha', hac, har, _, hva⟩ := (hleftSide.and hleft).exists
  obtain ⟨b', hb', hbc, hbr, hvb, _⟩ := (hrightSide.and hright).exists
  have horder : a' < b' := by
    have hda := (abs_lt.mp hac).2
    have hdb := (abs_lt.mp hbc).1
    dsimp [ε] at hda hdb
    linarith
  have hvar' : u.natDegree + 1 <
      2 * (sturmVariation u (neffSturmSecond u v) a' - sturmVariation u (neffSturmSecond u
        v) b') := by
    omega
  obtain ⟨pre, tail, f, g, k, hchain, hdegree, x, hx, hroot⟩ :=
    exists_linear_sturm_quotient_in_Ioo hu hdeg horder har hbr hvar'
  exact ⟨pre, tail, f, g, k, hchain, hdegree, x,
    ⟨(Set.mem_Ioi.mp ha').trans hx.1, hx.2.trans (Set.mem_Iio.mp hb')⟩, hroot⟩

end PolynomialSystems
