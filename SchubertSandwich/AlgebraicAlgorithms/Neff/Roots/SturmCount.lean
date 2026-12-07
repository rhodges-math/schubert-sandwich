
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Query

/-! # Sturm's real-root count with nonvanishing first terms at the endpoints -/

namespace PolynomialSystems

open Polynomial Filter Finset
open scoped Polynomial Topology BigOperators

/-- A sufficiently small punctured real neighborhood avoids any fixed finite set. -/
theorem eventually_avoid_finset (points : Finset ℝ) (center : ℝ) :
    ∀ᶠ y in 𝓝[≠] center, y ∉ points := by
  have havoid : ∀ᶠ y in 𝓝[≠] center, ∀ r ∈ points, y ≠ r := by
    apply points.eventually_all.mpr
    intro r _
    by_cases h : r = center
    · subst r
      exact self_mem_nhdsWithin
    · have hmem : center ∈ ({r} : Set ℝ)ᶜ := by simpa using Ne.symm h
      have hh : ∀ᶠ y in 𝓝 center, y ∈ ({r} : Set ℝ)ᶜ :=
        isOpen_compl_singleton.mem_nhds hmem
      simpa using hh.filter_mono nhdsWithin_le_nhds
  exact havoid.mono fun y h hy => h y hy rfl

private theorem exists_chainRegular_endpoint {p : ℝ[X]} (hc : IsCoprime p p.derivative)
    (hp : p ≠ 0) {a ε : ℝ} (ha : p.eval a ≠ 0) (hε : 0 < ε) :
    ∃ a', |a' - a| < ε ∧ (∀ f ∈ sturmSeq p p.derivative, f.eval a' ≠ 0) ∧
      sturmVariation p p.derivative a' = sturmVariation p p.derivative a ∧
      ∀ r ∈ p.roots.toFinset, (a' < r ↔ a < r) ∧ (r < a' ↔ r < a) := by
  classical
  let chainRoots := (sturmSeq p p.derivative).toFinset.biUnion fun f => f.roots.toFinset
  have hclose : ∀ᶠ u in 𝓝 a, |u - a| < ε := by
    have hh : ∀ᶠ u in 𝓝 a, u ∈ Metric.ball a ε := Metric.ball_mem_nhds a hε
    simpa only [Metric.mem_ball, Real.dist_eq] using hh
  have hcomparison : ∀ᶠ u in 𝓝 a, ∀ r ∈ p.roots.toFinset,
      (u < r ↔ a < r) ∧ (r < u ↔ r < a) := by
    apply p.roots.toFinset.eventually_all.mpr
    intro r hr
    have hne : r ≠ a := by
      intro h
      subst r
      exact ha ((Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp hr))
    rcases lt_or_gt_of_ne hne with hr | hr
    · filter_upwards [continuousAt_const.eventually_lt continuousAt_id hr] with u hu
      exact ⟨iff_of_false hu.not_gt hr.not_gt, iff_of_true hu hr⟩
    · filter_upwards [continuousAt_id.eventually_lt continuousAt_const hr] with u hu
      exact ⟨iff_of_true hu hr, iff_of_false hu.not_gt hr.not_gt⟩
  have hs : ∀ᶠ u in 𝓝[≠] a, |u - a| < ε ∧ u ∉ chainRoots ∧
      sturmVariation p p.derivative u = sturmVariation p p.derivative a ∧
      ∀ r ∈ p.roots.toFinset, (u < r ↔ a < r) ∧ (r < u ↔ r < a) := by
    filter_upwards [hclose.filter_mono nhdsWithin_le_nhds,
      eventually_avoid_finset chainRoots a,
      (eventually_sturmVariation_stable hc ha).filter_mono nhdsWithin_le_nhds,
      hcomparison.filter_mono nhdsWithin_le_nhds] with u h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨a', hclose', hnot, hsame, hcmp⟩ := hs.exists
  refine ⟨a', hclose', ?_, hsame, hcmp⟩
  intro f hf hzero
  exact hnot (Finset.mem_biUnion.mpr ⟨f, List.mem_toFinset.mpr hf,
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (ne_zero_of_mem_sturmSeq hf)).mpr hzero)⟩)

/-- Sturm's negative-remainder variation drop counts the distinct real roots
in an interval with nonzero values of the original polynomial at both endpoints. -/
theorem sturmVariation_sub_eq_card_roots {p : ℝ[X]} (hc : IsCoprime p p.derivative)
    {a b : ℝ} (hab : a ≤ b) (ha : p.eval a ≠ 0) (hb : p.eval b ≠ 0) :
    sturmVariation p p.derivative a - sturmVariation p p.derivative b =
      (p.roots.toFinset.filter fun r => a < r ∧ r < b).card := by
  classical
  rcases hab.lt_or_eq with hab | rfl
  · have hp : p ≠ 0 := by rintro rfl; exact ha eval_zero
    let ε := (b - a) / 3
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨a', hda, hfa, hva, hca⟩ := exists_chainRegular_endpoint hc hp ha hε
    obtain ⟨b', hdb, hfb, hvb, hcb⟩ := exists_chainRegular_endpoint hc hp hb hε
    have hord : a' ≤ b' := by
      have hda' := (abs_lt.mp hda).2
      have hdb' := (abs_lt.mp hdb).1
      dsimp [ε] at hda' hdb'
      linarith
    have hfilter : (p.roots.toFinset.filter fun r => a' < r ∧ r < b') =
        (p.roots.toFinset.filter fun r => a < r ∧ r < b) := by
      ext r
      simp only [Finset.mem_filter]
      exact and_congr_right fun hr => and_congr (hca r hr).1 (hcb r hr).2
    have h := sturmVariation_sub_eq_query (g := 1) hc hp hord hfa hfb (by simp)
    simp only [hva, hvb, eval_one, zero_lt_one, ite_true, hfilter, Finset.sum_const,
      nsmul_eq_mul, mul_one] at h
    omega
  · rw [Nat.sub_self]
    symm
    rw [Finset.card_eq_zero]
    exact Finset.filter_eq_empty_iff.mpr fun _ _ h => lt_asymm h.1 h.2

end PolynomialSystems
