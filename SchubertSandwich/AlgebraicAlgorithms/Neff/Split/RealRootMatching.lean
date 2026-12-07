import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.MatchingInvariants
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Real roots in the conjugation-preserving perturbation matching -/

namespace PolynomialSystems

open Complex Polynomial
open scoped Polynomial ComplexConjugate Classical

/-- A strict matching within half the source separation leaves the target roots distinct. -/
theorem matching_target_injective {ι κ : Type*} (source : ι → ℂ) (target : κ → ℂ)
    (matchRoots : ι ≃ κ) {radius : ℝ}
    (hclose : ∀ i, ‖source i - target (matchRoots i)‖ < radius)
    (hsep : ∀ i j, i ≠ j → 2 * radius ≤ ‖source i - source j‖) :
    Function.Injective target := by
  intro j k h
  by_contra hne
  have hf (j : κ) : ‖source (matchRoots.symm j) - target j‖ < radius := by
    simpa only [Equiv.apply_symm_apply] using hclose (matchRoots.symm j)
  have ht := norm_add_le (source (matchRoots.symm j) - target j)
    (target j - source (matchRoots.symm k))
  rw [sub_add_sub_cancel, h, norm_sub_rev (target k)] at ht
  have hj := hf j
  rw [h] at hj
  linarith [hj, hf k, hsep _ _ (fun h => hne (matchRoots.symm.injective h))]

/-- The matching restricts to a bijection on real roots and retains the
same distance bound for their real coordinates. -/
theorem matching_realRootEquiv {ι κ : Type*} (source : ι → ℂ) (target : κ → ℂ)
    (matchRoots : ι ≃ κ) (sourceConj : ι → ι) (targetConj : κ → κ)
    (hs : ∀ i, source (sourceConj i) = conj (source i))
    (ht : ∀ j, target (targetConj j) = conj (target j))
    (hinj : Function.Injective source) {radius : ℝ}
    (hclose : ∀ i, ‖source i - target (matchRoots i)‖ < radius)
    (hsep : ∀ i j, i ≠ j → 2 * radius ≤ ‖source i - source j‖) :
    ∃ f : {i // (source i).im = 0} ≃ {i // (target i).im = 0},
      ∀ i, |(source i.val).re - (target (f i).val).re| < radius := by
  have htinj := matching_target_injective source target matchRoots hclose hsep
  have h (i : ι) : (source i).im = 0 ↔ (target (matchRoots i)).im = 0 := by
    refine ⟨matching_real_root source target matchRoots sourceConj targetConj hs ht hinj
      hclose hsep, ?_⟩
    intro hi
    have he : targetConj (matchRoots i) = matchRoots i :=
      htinj ((ht _).trans (Complex.ext (by simp) (by simp [hi])))
    have hm := matching_commutes_conjugation source target matchRoots sourceConj targetConj
      hs ht hclose hsep i
    rw [he] at hm
    have hi' := matchRoots.injective hm
    have hc := congrArg Complex.im (hs i)
    rw [hi', Complex.conj_im] at hc
    linarith
  let f := matchRoots.subtypeEquiv (p := fun i => (source i).im = 0)
    (q := fun j => (target j).im = 0) h
  refine ⟨f, fun i => ?_⟩
  have hnorm := Complex.abs_re_le_norm (source i.val - target (matchRoots i.val))
  rw [Complex.sub_re] at hnorm
  exact hnorm.trans_lt (hclose i.val)

/-- The real roots of a real polynomial are exactly the real-coordinate list
obtained by restricting its complex roots to the real axis. -/
theorem complexification_real_roots (p : ℝ[X]) :
    ((p.map Complex.ofRealHom).roots.filter (fun z => z.im = 0)).map Complex.re = p.roots := by
  classical
  have hrange (z : ℂ) : z.im = 0 ↔ z ∈ Complex.ofRealHom.range := by
    constructor
    · intro hz
      exact ⟨z.re, Complex.ext (by simp) (by simp [hz])⟩
    · rintro ⟨y, rfl⟩
      simp
  have hfilter : ((p.map Complex.ofRealHom).roots.filter (fun z => z.im = 0)) =
      (p.map Complex.ofRealHom).roots.filter (· ∈ Complex.ofRealHom.range) :=
    Multiset.filter_congr fun z _ => hrange z
  rw [hfilter, Polynomial.filter_roots_map_range_eq_map_roots
    (f := Complex.ofRealHom) Complex.ofReal_injective, Multiset.map_map]
  simp

end PolynomialSystems
