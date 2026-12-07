import SchubertSandwich.RealAlgebraicSets.Roadmaps.SamplingSegment
import SchubertSandwich.RealAlgebraicSets.Roadmaps.StandardPartEvaluation
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmDefinableStandardParts

/-! # Bounded roots of the enclosing sampling level -/

namespace RealAlgebraicSets

open Set MvPolynomial

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] {k : ℕ}

/-- The deformation by the positive algebraic infinitesimal. -/
noncomputable def infinitesimalSamplingDeformation
    (p height : MvPolynomial (Fin (k + 1)) K) :
    MvPolynomial (Fin (k + 1)) (InfinitesimalField K) :=
  samplingDeformation (MvPolynomial.map (infinitesimalFieldConstant K) p)
    (MvPolynomial.map (infinitesimalFieldConstant K) height) (boundedInfinitesimalParameter K).val

omit [IsRealClosed K] in
private theorem eval_deformation_in_boundedRing
    (p height : MvPolynomial (Fin (k + 1)) K) (z : Fin (k + 1) → boundedInfinitesimalSubring K)
    (hz : eval (fun i => (z i).val) (infinitesimalSamplingDeformation p height) = 0) :
    let c := boundedInfinitesimalConstant K
    eval z (samplingDeformation (MvPolynomial.map c p) (MvPolynomial.map c height)
      (boundedInfinitesimalParameter K)) = 0 := by
  let c := boundedInfinitesimalConstant K
  let f := (boundedInfinitesimalSubring K).subtype
  dsimp only
  apply Subtype.val_injective
  change f (eval z (samplingDeformation (MvPolynomial.map c p) (MvPolynomial.map c height)
    (boundedInfinitesimalParameter K))) = 0
  change (f.comp (eval z)) (samplingDeformation (MvPolynomial.map c p) (MvPolynomial.map c height)
    (boundedInfinitesimalParameter K)) = 0
  rw [show MvPolynomial.eval z = eval₂Hom (RingHom.id _) z from rfl, comp_eval₂Hom,
    RingHom.comp_id, eval₂Hom_samplingDeformation, eval₂Hom_map_hom, eval₂Hom_map_hom]
  have hg : f.comp c = infinitesimalFieldConstant K := rfl
  rw [hg]
  have hz' : eval (fun i => (z i).val) (infinitesimalSamplingDeformation p height) =
      (1 - (boundedInfinitesimalParameter K).val) *
        eval₂Hom (infinitesimalFieldConstant K) (fun i => (z i).val) p +
        (boundedInfinitesimalParameter K).val *
          eval₂Hom (infinitesimalFieldConstant K) (fun i => (z i).val) height := by
    rw [infinitesimalSamplingDeformation, show MvPolynomial.eval (fun i => (z i).val) =
      eval₂Hom (RingHom.id _) (fun i => (z i).val) from rfl, eval₂Hom_samplingDeformation,
      eval₂Hom_map_hom, eval₂Hom_map_hom, RingHom.id_comp, RingHom.id_apply]
  exact hz'.symm.trans hz

/-- Taking standard parts of bounded roots of the enclosing level gives
roots of the original polynomial. -/
theorem eval_standardPart_of_bounded_root (hK : HasQuadraticFactors K)
    (p height : MvPolynomial (Fin (k + 1)) K) (z : Fin (k + 1) → boundedInfinitesimalSubring K)
    (hz : eval (fun i => (z i).val) (infinitesimalSamplingDeformation p height) = 0) :
    eval (fun i => infinitesimalStandardPart hK (z i)) p = 0 := by
  have h := congrArg (infinitesimalStandardPart hK) (eval_deformation_in_boundedRing p height z hz)
  rw [map_zero] at h
  change infinitesimalStandardPart hK (eval₂Hom (RingHom.id _) z _) = 0 at h
  rw [eval₂Hom_samplingDeformation, RingHom.id_apply, eval₂Hom_map_hom, eval₂Hom_map_hom,
    RingHom.id_comp,
    map_add, map_mul, map_mul, map_sub, map_one, infinitesimalStandardPart_parameter,
    sub_zero, one_mul, zero_mul, add_zero] at h
  exact (infinitesimalStandardPart_eval₂ hK p z).symm.trans h

omit [IsRealClosed K] in
private theorem abs_infinitesimalFieldConstant (x : K) :
    |infinitesimalFieldConstant K x| = infinitesimalFieldConstant K |x| := by
  let f := infinitesimalFieldConstant K
  have hf := (infinitesimalFieldConstant_strictMono K).monotone
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by simpa only [map_zero] using hf h)]
  · rw [abs_of_nonpos h, abs_of_nonpos (by simpa only [map_zero] using hf h), map_neg]

omit [IsRealClosed K] in
private theorem to_bounded_coordinate {s : K} (hs : 0 < s) (x : K)
    (z : InfinitesimalField K) (habs : |z - infinitesimalFieldConstant K x| ≤
      infinitesimalFieldConstant K s) :
    z ∈ boundedInfinitesimalSubring K := by
  let f := infinitesimalFieldConstant K
  have habs' : |f x| = f |x| := abs_infinitesimalFieldConstant x
  refine ⟨s + |x|, add_pos_of_pos_of_nonneg hs (abs_nonneg _), ?_⟩
  change |z| ≤ f (s + |x|)
  rw [map_add, ← habs']
  exact (abs_sub_abs_le_abs_sub z (f x)).trans habs |> sub_le_iff_le_add.mp

end RealAlgebraicSets
