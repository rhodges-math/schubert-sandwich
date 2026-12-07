import SchubertSandwich.RealAlgebraicSets.Roadmaps.BoundedWeakDeformation
import SchubertSandwich.RealAlgebraicSets.Roadmaps.PseudocriticalBandComponents
import SchubertSandwich.RealAlgebraicSets.Roadmaps.BallSlackRadius
import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableWeakBand

/-! # A finite critical-height set controlling all bounded level slices -/

namespace RealAlgebraicSets

open Set MvPolynomial PolynomialSystems PolynomiallyDefinableSet

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] {n I : ℕ}

/-- A bounded weak polynomial set has a finite set of exceptional heights.
If a closed band contains at most its specified exceptional height, each
component of the band meets that level in a component of the level set. -/
theorem exists_pseudocritical_weak_level_set
    (hK : HasQuadraticFactors K) (e : ℝ →+* K) (he : StrictMono e)
    (p : Fin I → MvPolynomial (Fin n) K) (g : MvPolynomial (Fin n) K)
    {d : ℕ} (hd : 2 < d) (heven : Even d)
    (hp : ∀ i, (p i).totalDegree < d) (hg : g.totalDegree < d)
    {r : K} (hr : 0 ≤ r) (hbounded : ∀ x : Fin n → K, (∀ j, 0 ≤ eval x (p j)) → ∀ i, |x i| ≤ r) :
    let U := {x : Fin n → K | ∀ j, 0 ≤ eval x (p j)}
    ∃ H : Set K, H.Finite ∧ H.ncard ≤ ∑ j : Fin (n + 1), (I + 1) ^ j.val * (d * (j.val + 1)) ^ n ∧
      ∀ {a b c : K}, c ∈ Icc a b → H ∩ Icc a b ⊆ {c} →
        ∀ D : PolynomiallyDefinableSet K n,
          IsDefinableComponent {x ∈ U | eval x g ∈ Icc a b} D.points →
          IsDefinableComponent (U ∩ (fun x => eval x g) ⁻¹' {c})
            (D.points ∩ (fun x => eval x g) ⁻¹' {c}) := by
  dsimp only
  let L := InfinitesimalField K
  let f := infinitesimalFieldConstant K
  let hf := infinitesimalFieldConstant_strictMono K
  let U := {x : Fin n → K | ∀ j, 0 ≤ eval x (p j)}
  obtain ⟨R, _, hR, hball⟩ := exists_ball_radius_with_slack (L := K) (n := n) r hr
  obtain ⟨Q, G, η, hη, hηsmall, hbox, hinclude, hrow, hheight, C, hC, hcard, hcritical⟩ :=
    exists_bounded_weak_deformation p g hd heven hp hg hR
  have hstd := finite_limitingCriticalHeights hK hC
  refine ⟨limitingCriticalHeights hK C, hstd.1, hstd.2.trans hcard, ?_⟩
  intro a b c hc hone D hD
  let a' := f a - η
  let b' := f b + η
  let P : Fin 0 → MvPolynomial (Fin n) L := Fin.elim0
  let V := basicPolynomialPoints P Q
  obtain ⟨A, hA⟩ := exists_definable_weak_band_with_ball p g a b R 1
  have hAeq : A.points = {x ∈ U | eval x g ∈ Icc a b} := by
    ext x
    change x ∈ (A.mapParameters (RingHom.id K)).points ↔ x ∈ _
    rw [hA]
    simp only [eval₂_id, RingHom.id_apply, mem_ofPred_eq, U]
    exact ⟨fun h => ⟨h.1, h.2.1⟩,
      fun h => ⟨h.1, h.2, hball (RingHom.id K) strictMono_id x (hbounded x h.1)⟩⟩
  obtain ⟨S, _, _, hball'⟩ := exists_ball_radius_with_slack (L := L) (n := n) (f R) (by
    simpa only [map_zero] using hf.monotone hR.le)
  obtain ⟨B, hB⟩ := exists_definable_weak_band_with_ball Q G a' b' S 1
  have hBeq : B.points = {x ∈ V | eval x G ∈ Icc a' b'} := by
    ext x
    change x ∈ (B.mapParameters (RingHom.id L)).points ↔ x ∈ _
    rw [hB]
    constructor
    · intro h
      exact ⟨⟨fun i => Fin.elim0 i, h.1⟩, h.2.1⟩
    · intro h
      exact ⟨h.1.2, h.2, hball' (RingHom.id L) strictMono_id x (hbox x h.1)⟩
  have hEmb : (A.mapParameters f).points ⊆ B.points := by
    intro z hz
    obtain ⟨hpz, hgz, hsz⟩ := (hA L f z).mp hz
    have hsz' : ∑ i, z i ^ 2 ≤ f R ^ 2 := (le_add_of_nonneg_right zero_le_one).trans (by
      simpa only [map_one] using hsz)
    have hBoxz := abs_le_of_sqsum_le_radius (by
      simpa only [map_zero] using hf.monotone hR.le) z hsz'
    have hzV : z ∈ V := hinclude z hBoxz hpz (by simpa only [map_one] using hsz)
    have h' := abs_le.mp (hheight z hzV)
    rw [hBeq]
    exact ⟨hzV, by
      change f a - η ≤ eval z G ∧ eval z G ≤ f b + η
      exact ⟨by linarith [hgz.1, h'.1], by linarith [hgz.2, h'.2]⟩⟩
  have hηneg := hηsmall.neg
  have hlim : standardPartImage f B.points ⊆ A.points := by
    rintro x ⟨z, hz, hnear⟩
    have hzB := hBeq ▸ hz
    have hxU : x ∈ U := by
      intro i
      have hv := eval₂_infinitesimally_near_eval hK (p i) x z hnear
      apply le_of_infinitesimally_near_le hK (a := 0) (b := eval x (p i)) ?_ hv (hrow z hzB.1 i)
      simpa only [map_zero, sub_zero] using hηneg
    have hlow : InfinitesimalOver f (a' - f a) := by
      simpa only [a', sub_sub_cancel_left] using hηneg
    have hhigh : InfinitesimalOver f (b' - f b) := by
      simpa only [b', add_sub_cancel_left] using hηsmall
    have hdiff : InfinitesimalOver f (eval z G - eval₂ f z g) := fun t ht =>
      (hheight z hzB.1).trans_lt (by simpa only [abs_of_pos hη] using hηsmall t ht)
    have heval := hdiff.add (eval₂_infinitesimally_near_eval hK g x z hnear)
    have hv : InfinitesimalOver f (eval z G - f (eval x g)) := by
      convert heval using 1
      ring
    exact hAeq.symm ▸ ⟨hxU, le_of_infinitesimally_near_le hK hlow hv hzB.2.1,
      le_of_infinitesimally_near_le hK hv hhigh hzB.2.2⟩
  exact regularDeformation_level_component hK e he g G P Q U A D B hc hη hηsmall hAeq
    (hAeq.symm ▸ hD) hBeq hR hbox hEmb hlim hheight C hC hcritical
    (critical_height_near_unique_limit hK C hone hη.le hηsmall)

end RealAlgebraicSets
