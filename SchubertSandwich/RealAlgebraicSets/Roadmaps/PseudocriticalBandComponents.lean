import SchubertSandwich.RealAlgebraicSets.Roadmaps.BasicCentralTrace
import SchubertSandwich.RealAlgebraicSets.Roadmaps.ClippedDeformedBand
import SchubertSandwich.RealAlgebraicSets.Roadmaps.DeformedCentralLevel
import SchubertSandwich.RealAlgebraicSets.Roadmaps.PerturbedComponentLimit

/-! # Component slices at a single limiting critical height -/

namespace RealAlgebraicSets

open Set MvPolynomial PolynomialSystems PolynomiallyDefinableSet

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] {n E I : ℕ}

/-- A bounded deformation with only one limiting critical height in a
closed band preserves components upon slicing at that old height. -/
theorem regularDeformation_level_component
    (hK : HasQuadraticFactors K) (e : ℝ →+* K) (he : StrictMono e)
    (g : MvPolynomial (Fin n) K) (G : MvPolynomial (Fin n) (InfinitesimalField K))
    (P : Fin E → MvPolynomial (Fin n) (InfinitesimalField K))
    (Q : Fin I → MvPolynomial (Fin n) (InfinitesimalField K))
    (U : Set (Fin n → K)) (A C : PolynomiallyDefinableSet K n)
    (B : PolynomiallyDefinableSet (InfinitesimalField K) n) {a b c : K} (hc : c ∈ Icc a b)
    {η : InfinitesimalField K} (hη : 0 < η) (hηsmall : InfinitesimalOver
      (infinitesimalFieldConstant K) η)
    (hA : A.points = {x ∈ U | eval x g ∈ Icc a b})
    (hC : IsDefinableComponent A.points C.points)
    (hB : B.points = {x ∈ basicPolynomialPoints P Q | eval x G ∈
      Icc (infinitesimalFieldConstant K a - η) (infinitesimalFieldConstant K b + η)})
    {R : K} (hR : 0 < R)
    (hbound : ∀ x ∈ basicPolynomialPoints P Q, ∀ i, |x i| ≤ infinitesimalFieldConstant K R)
    (henlarge : (A.mapParameters (infinitesimalFieldConstant K)).points ⊆ B.points)
    (hlimit : standardPartImage (infinitesimalFieldConstant K) B.points ⊆ A.points)
    (hG : ∀ z ∈ basicPolynomialPoints P Q, |eval z G - eval₂ (infinitesimalFieldConstant K) z g| ≤
      η)
    (critical : Set (InfinitesimalField K)) (hfinite : critical.Finite)
    (hcritical : ∀ x ∈ basicPolynomialPoints P Q, ¬BasicRegularPoint P Q G x → eval x G ∈ critical)
    (hnear : ∀ h ∈ critical, h ∈ Icc (infinitesimalFieldConstant K a - η)
      (infinitesimalFieldConstant K b + η) → InfinitesimalOver (infinitesimalFieldConstant K) (h -
        infinitesimalFieldConstant K c)) :
    IsDefinableComponent (U ∩ (fun x => eval x g) ⁻¹' {c})
      (C.points ∩ (fun x => eval x g) ⁻¹' {c}) := by
  let f := infinitesimalFieldConstant K
  let hf := infinitesimalFieldConstant_strictMono K
  let hL := hasQuadraticFactors_infinitesimalField hK
  let a' := f a - η
  let b' := f b + η
  have hca : a' < f c := (sub_lt_self _ hη).trans_le (hf.monotone hc.1)
  have hcb : f c < b' := (hf.monotone hc.2).trans_lt (lt_add_of_pos_right _ hη)
  obtain ⟨r, hr, hrsmall, horder, hleft, hright, hstrip⟩ :=
    exists_clipped_deformed_band f hf hη hηsmall (hca.trans hcb) ⟨hca.le,
      hcb.le⟩ critical hfinite hnear
  let l := max a' (f c - r)
  let u := min b' (f c + r)
  have hbox (x : Fin n → InfinitesimalField K) (hx : x ∈ B.points) (i : Fin n) : |x i| ≤ f R :=
    hbound x (hB ▸ hx).1 i
  obtain ⟨D, hD, hDC, hDpart⟩ :=
    exists_perturbed_component_with_limit hK A C hC B hR hbox henlarge hlimit
  have hreg {s t : InfinitesimalField K} (hb : Disjoint critical (Icc s t))
      (x : Fin n → InfinitesimalField K) (hx : x ∈ basicPolynomialPoints P Q) (hv : eval x G ∈
        Icc s t) :
      BasicRegularPoint P Q G x := by
    by_contra h
    exact Set.disjoint_left.mp hb (hcritical x hx h) hv
  have hR' : ∃ R' > 0, ∀ x ∈ basicPolynomialPoints P Q, ∀ i, |x i| < R' :=
    ⟨f R + 1, add_pos (hf hR) one_pos,
      fun x hx i => (hbound x hx i).trans_lt (lt_add_of_pos_right _ one_pos)⟩
  have hconn := isDefinablyConnected_basic_central_trace hL (f.comp e) (hf.comp he) P Q G horder hR'
    (fun h x hx hxg => hreg (hleft h) x hx hxg)
    (fun h x hx hxg => hreg (hright h) x hx hxg) D (hB ▸ hD)
  have heq : D.points ∩ {x ∈ basicPolynomialPoints P Q | eval x G ∈ Icc l u} =
      {z ∈ D.points | |eval z G - f c| ≤ r} := by
    ext z
    change (z ∈ D.points ∧ z ∈ basicPolynomialPoints P Q ∧ eval z G ∈ Icc l u) ↔
      z ∈ D.points ∧ |eval z G - f c| ≤ r
    apply and_congr_right
    intro hz
    have hzB := hB ▸ hD.1 hz
    rw [hstrip]
    exact ⟨fun h => h.2.2, fun h => ⟨hzB.1, hzB.2, h⟩⟩
  obtain ⟨T, hT⟩ := exists_definable_absolute_height_band D G (f c) r
  have hTconn : IsDefinablyConnected T.points := by rwa [hT, ← heq]
  obtain ⟨L, hLparts, _, hLconn⟩ := exists_definable_standardPart_limit hK T
  have hLconn' := hLconn hTconn R hR (fun z hz i => hbox z (hD.1 (hT ▸ hz).1) i)
  have hslice := standardPart_deformedBand_eq_level hK g G C.points D.points
    (fun x hx => hDC ((mem_mapParameters_iff hK hL f hf C x).mpr hx)) hDpart.subset hη.le hr.le
      hηsmall hrsmall
    (fun z hz => hG z (hB ▸ hD.1 hz).1) c
  rw [hLparts, hT, hslice] at hLconn'
  refine ⟨fun x hx => ⟨(hA ▸ hC.1 hx.1).1, hx.2⟩, hLconn', ?_⟩
  intro W hW hWconn hhit
  have hWA : W ⊆ A.points := by
    intro x hx
    have h := hW hx
    rw [hA]
    refine ⟨h.1, ?_⟩
    rw [show eval x g = c from h.2]
    exact hc
  have hWC := hC.2.2 W hWA hWconn (hhit.mono (Set.inter_subset_inter_left _ inter_subset_left))
  exact fun x hx => ⟨hWC hx, (hW hx).2⟩

end RealAlgebraicSets
