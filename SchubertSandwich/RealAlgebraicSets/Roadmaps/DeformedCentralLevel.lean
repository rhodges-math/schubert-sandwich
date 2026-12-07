import SchubertSandwich.RealAlgebraicSets.Roadmaps.CentralBandLimit
import SchubertSandwich.RealAlgebraicSets.Roadmaps.NearPolynomialEvaluation
import SchubertSandwich.PolynomialSystems.Roadmaps.AllSignAtoms

/-! # The limit of an infinitesimally widened level of a deformation -/

namespace RealAlgebraicSets

open Set MvPolynomial PolynomialSystems PolynomiallyDefinableSet

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] {n : ℕ}

omit [IsRealClosed K] in
private theorem infinitesimal_of_abs_le {η x : InfinitesimalField K}
    (hη : 0 ≤ η) (hηsmall : InfinitesimalOver (infinitesimalFieldConstant K) η)
    (hx : |x| ≤ η) : InfinitesimalOver (infinitesimalFieldConstant K) x := by
  intro t ht
  exact hx.trans_lt (by simpa only [abs_of_nonneg hη] using hηsmall t ht)

/-- A nearby polynomial gives the same central level after taking
standard parts if the central radius includes the perturbation. -/
theorem standardPart_deformedBand_eq_level (hK : HasQuadraticFactors K)
    (g : MvPolynomial (Fin n) K) (G : MvPolynomial (Fin n) (InfinitesimalField K))
    (C : Set (Fin n → K)) (D : Set (Fin n → InfinitesimalField K))
    (hcontains : ∀ x ∈ C, (infinitesimalFieldConstant K ∘ x) ∈ D)
    (hlimit : standardPartImage (infinitesimalFieldConstant K) D ⊆ C)
    {η r : InfinitesimalField K} (hη : 0 ≤ η) (hηr : η ≤ r)
    (hηsmall : InfinitesimalOver (infinitesimalFieldConstant K) η)
    (hrsmall : InfinitesimalOver (infinitesimalFieldConstant K) r)
    (hG : ∀ z ∈ D, |eval z G - eval₂ (infinitesimalFieldConstant K) z g| ≤ η) (c : K) :
    let f := infinitesimalFieldConstant K
    standardPartImage f {z ∈ D | |eval z G - f c| ≤ r} = C ∩ (fun z => eval z g) ⁻¹' {c} := by
  let f := infinitesimalFieldConstant K
  ext x
  constructor
  · rintro ⟨z, ⟨hz, hv⟩, hxz⟩
    have hdiff := (infinitesimal_of_abs_le hη hηsmall (hG z hz)).neg
    have hlevel := infinitesimal_of_abs_le (hη.trans hηr) hrsmall hv
    have he : eval₂ f z g - f c = -(eval z G - eval₂ f z g) + (eval z G - f c) := by ring
    exact ⟨hlimit ⟨z, hz, hxz⟩, eval_eq_of_infinitesimal_level hK g x z c hxz
      (he ▸ hdiff.add hlevel)⟩
  · rintro ⟨hx, hxg⟩
    have hz := hcontains x hx
    refine ⟨f ∘ x, ⟨hz, ?_⟩, fun i t ht => ?_⟩
    · have he : eval₂ f (f ∘ x) g = f c := by
        rw [show eval₂ f (f ∘ x) g = f (eval x g) by
          change eval₂ f (f ∘ x) g = f (eval₂ (RingHom.id K) x g)
          rw [eval₂_comp_left, RingHom.comp_id]]
        exact congrArg f (show eval x g = c from hxg)
      have ht := hG (f ∘ x) hz
      rw [he] at ht
      exact ht.trans hηr
    · change |f (x i) - f (x i)| < f t
      simpa only [sub_self, abs_zero, map_zero] using
        infinitesimalFieldConstant_strictMono K ht

/-- Intersecting any definable set with a closed height band gives
a definable set with the stated points. -/
theorem exists_definable_absolute_height_band {L : Type} [Field L] [LinearOrder L]
    [IsStrictOrderedRing L]
    (D : PolynomiallyDefinableSet L n) (G : MvPolynomial (Fin n) L) (c r : L) :
    ∃ T : PolynomiallyDefinableSet L n, T.points = {z ∈ D.points | |eval z G - c| ≤ r} := by
  let P : Fin 2 → MvPolynomial (Fin n) L := ![G - C (c - r), C (c + r) - G]
  obtain ⟨B, hB⟩ := exists_parameterized_signFormula P (fun _ => .ge) (SignFormula.conjunctionAll 2)
  refine ⟨D.inter B, ?_⟩
  ext x
  rw [PolynomiallyDefinableSet.mem_inter_iff D B x]
  apply and_congr_right
  intro _
  change x ∈ (B.mapParameters (RingHom.id L)).points ↔ |eval x G - c| ≤ r
  rw [hB, SignFormula.conjunctionAll_holds]
  simp only [Fin.forall_fin_two, P, Matrix.cons_val_zero, Matrix.cons_val_one, signTestInField,
    ← eval₂_id, eval₂_sub, eval₂_C, RingHom.id_apply]
  constructor
  · rintro ⟨hl, hu⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro h
    obtain ⟨hl, hu⟩ := abs_le.mp h
    exact ⟨by linarith, by linarith⟩

end RealAlgebraicSets
