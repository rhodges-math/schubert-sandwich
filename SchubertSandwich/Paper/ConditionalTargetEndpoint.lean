import SchubertSandwich.PolynomialSystems.Renegar
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-! # Endpoints of a sign component are roots of output polynomials -/

namespace Sandwich

open Set Filter PolynomialSystems
open scoped Topology

private theorem eventually_sign {e : ℝ} (atom : UnivariateSignAtom)
    (h : atom.holds e) (hn : atom.polynomial ≠ 0 →
      atom.polynomial.eval₂ (Int.castRingHom ℝ) e ≠ 0) :
    ∀ᶠ x in 𝓝 e, atom.holds x := by
  obtain ⟨p, test⟩ := atom
  by_cases hp : p = 0
  · subst p
    exact Eventually.of_forall fun x => by
      simpa only [UnivariateSignAtom.holds, Polynomial.eval₂_zero] using h
  have he := hn hp
  let f := p.eval₂ (Int.castRingHom ℝ)
  have hc : ContinuousAt f e := (p.continuous_eval₂ _).continuousAt
  change f e ≠ 0 at he
  change test.holds (f e) at h
  change ∀ᶠ x in 𝓝 e, test.holds (f x)
  rcases lt_or_gt_of_ne he with hlo | hhi
  · filter_upwards [hc.eventually_lt continuousAt_const hlo] with x hx
    cases test <;> simp_all [SignTest.holds, hlo.le, hx.le, hlo.ne, hx.ne, not_le_of_gt hlo]
    linarith
  · filter_upwards [continuousAt_const.eventually_lt hc hhi] with x hx
    cases test <;> simp_all [SignTest.holds, hhi.le, hx.le, hhi.ne', hx.ne', not_le_of_gt hhi]
    linarith

private theorem eventually_clause {e : ℝ} (atoms : List UnivariateSignAtom)
    (h : ∀ atom ∈ atoms, atom.holds e)
    (hn : ∀ atom ∈ atoms, atom.polynomial ≠ 0 →
      atom.polynomial.eval₂ (Int.castRingHom ℝ) e ≠ 0) :
    ∀ᶠ x in 𝓝 e, ∀ atom ∈ atoms, atom.holds x := by
  induction atoms with
  | nil => simp
  | cons atom atoms ih =>
    have ha := eventually_sign atom (h atom (by simp)) (hn atom (by simp))
    have hs := ih (fun a ha => h a (by simp [ha])) (fun a ha => hn a (by simp [ha]))
    filter_upwards [ha, hs] with x hax hsx
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hax
    · exact hsx a ha

private theorem targetBoundaryPoint_root (output : RealQEOutput) {e y : ℝ}
    (he : e ∈ connectedComponentIn {x | output.holds x} y)
    (hedge : e ∉ interior (connectedComponentIn {x | output.holds x} y)) :
    ∃ p ∈ output.flatten, p.polynomial ≠ 0 ∧
      p.polynomial.eval₂ (Int.castRingHom ℝ) e = 0 := by
  classical
  let J : Set ℝ := {x | output.holds x}
  obtain ⟨atoms, hm, hok⟩ := connectedComponentIn_subset J y he
  by_contra hn
  push Not at hn
  have hev := eventually_clause atoms hok
    (fun p hp => hn p (List.mem_flatten.mpr ⟨atoms, hm, hp⟩))
  have hnj : J ∈ 𝓝 e := hev.mono fun x hx => ⟨atoms, hm, hx⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnj
  have hs : Ioo (e - ε) (e + ε) ⊆ J := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have heI : e ∈ Ioo (e - ε) (e + ε) := ⟨by linarith, by linarith⟩
  have hC := isPreconnected_Ioo.subset_connectedComponentIn heI hs
  rw [← connectedComponentIn_eq he] at hC
  exact hedge (mem_interior_iff_mem_nhds.mpr (mem_of_superset (isOpen_Ioo.mem_nhds heI) hC))

/-- Either endpoint of a compact component is a root of a nonzero output polynomial. -/
theorem targetComponentEndpoint_root (output : RealQEOutput) {y a b e : ℝ} (hab : a ≤ b)
    (h : connectedComponentIn {x | output.holds x} y = Icc a b)
    (hend : e = a ∨ e = b) :
    ∃ p ∈ output.flatten, p.polynomial ≠ 0 ∧
      p.polynomial.eval₂ (Int.castRingHom ℝ) e = 0 := by
  apply targetBoundaryPoint_root (y := y) output
  · rw [h]
    rcases hend with rfl | rfl
    · exact left_mem_Icc.mpr hab
    · exact right_mem_Icc.mpr hab
  · rw [h, interior_Icc]
    rcases hend with rfl | rfl <;> simp

/-- The left endpoint gives the root used to decode a record. -/
theorem targetEndpoint_root (output : RealQEOutput) {y a b : ℝ} (hab : a ≤ b)
    (h : connectedComponentIn {x | output.holds x} y = Icc a b) :
    ∃ p ∈ output.flatten, p.polynomial ≠ 0 ∧
      p.polynomial.eval₂ (Int.castRingHom ℝ) a = 0 :=
  targetComponentEndpoint_root output hab h (Or.inl rfl)

end Sandwich
