import SchubertSandwich.PolynomialSystems.Elimination.LocalAffineRootProjection
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Constancy of the number of finite simple roots along the parameter plane -/

namespace PolynomialSystems

open MvPolynomial Set

private theorem locallyConstant_covering_fiber_card {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X] {p : E → X} (h : IsCoveringMap p) :
    IsLocallyConstant (fun t => Nat.card (p ⁻¹' {t})) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro t
  obtain ⟨hdisc, U, htU, hU, hfU, H, hH⟩ := h t
  refine ⟨U, hU, htU, fun s hsU => ?_⟩
  let atT : IsEvenlyCovered p t (p ⁻¹' {t}) := ⟨hdisc, U, htU, hU, hfU, H, hH⟩
  let atS : IsEvenlyCovered p s (p ⁻¹' {t}) := ⟨hdisc, U, hsU, hU, hfU, H, hH⟩
  exact Nat.card_congr (atS.fiberHomeomorph.symm.trans atT.fiberHomeomorph).toEquiv

variable {σ : Type*} [Fintype σ]

/-- A complex parameter plane with finitely many excluded values has constant root count
when roots are simple and there are no projective zeros at infinity. -/
theorem card_affine_roots_eq_of_regular_compl (F : σ → MvPolynomial σ (Polynomial ℂ))
    (d : ℕ) (hdegree : ∀ t i, (specializePolynomial t (F i)).totalDegree ≤ d)
    {bad : Set ℂ} (hbad : bad.Finite)
    (hinfinity : ∀ t ∉ bad, ∀ v : Option σ → ℂ, v none = 0 →
      (∀ i, aeval v (homogenizeAt d (specializePolynomial t (F i))) = 0) → v = 0)
    (hsimple : ∀ t ∉ bad, ∀ x, (∀ i, aeval x (specializePolynomial t (F i)) = 0) →
      IsSimpleRoot (fun i => specializePolynomial t (F i)) x) {s t : ℂ}
    (hs : s ∉ bad) (ht : t ∉ bad) :
    Nat.card {x : σ → ℂ | ∀ i, aeval x (specializePolynomial s (F i)) = 0} =
      Nat.card {x : σ → ℂ | ∀ i, aeval x (specializePolynomial t (F i)) = 0} := by
  let U := badᶜ
  let f := fun a i => specializePolynomial a (F i)
  let p := affineRootProjection f U
  have hcontinuous (i : σ) : Continuous (fun z : ℂ × (Option σ → ℂ) =>
      aeval z.2 (homogenizeAt d (f z.1 i))) := by
    simpa only [f, specializePolynomial, map_homogenizeAt] using
      continuous_specialized_aeval (homogenizeAt d (F i))
  have hproper : IsProperMap p := affineRootProjection_proper f (fun _ => d)
    hdegree hcontinuous hinfinity
  have hlocal : IsLocalHomeomorph p := affineRootProjection_local F U hsimple
  have hcover : IsCoveringMap p := by
    rw [isCoveringMap_iff_isCoveringMapOn_univ]
    refine hproper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn ?_ hlocal.isLocalHomeomorphOn
    intro a _
    apply (hproper.isCompact_preimage isCompact_singleton).finite
    apply IsDiscrete.of_openPartialHomeomorph p Subset.rfl
    intro x _
    obtain ⟨e, he, hproj⟩ := hlocal x
    exact ⟨e, he, hproj.symm⟩
  have hconn : IsPathConnected U := hbad.countable.isPathConnected_compl_of_one_lt_rank (by
    rw [Complex.rank_real_complex]
    exact Nat.one_lt_ofNat)
  let : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp hconn
  let s' : U := ⟨s, hs⟩
  let t' : U := ⟨t, ht⟩
  have hc := (locallyConstant_covering_fiber_card hcover).apply_eq_of_preconnectedSpace s' t'
  exact (Nat.card_congr (affineRootFiberEquiv f U s')).symm.trans
    (hc.trans (Nat.card_congr (affineRootFiberEquiv f U t')))

end PolynomialSystems
