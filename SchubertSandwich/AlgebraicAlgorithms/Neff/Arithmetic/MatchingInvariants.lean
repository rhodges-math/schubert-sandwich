
import SchubertSandwich.AlgebraicAlgorithms.Neff.Roots.RootMatching

/-! # Properties retained by the perturbation matching -/

namespace PolynomialSystems

open Complex
open scoped ComplexConjugate

/-- A matching closer than half the source separation respects conjugation. -/
theorem matching_commutes_conjugation {ι κ : Type*} (source : ι → ℂ) (target : κ → ℂ)
    (matchRoots : ι ≃ κ) (sourceConj : ι → ι) (targetConj : κ → κ)
    (hs : ∀ i, source (sourceConj i) = conj (source i))
    (ht : ∀ j, target (targetConj j) = conj (target j)) {radius : ℝ}
    (hclose : ∀ i, ‖source i - target (matchRoots i)‖ < radius)
    (hsep : ∀ i j, i ≠ j → 2 * radius ≤ ‖source i - source j‖) (i : ι) :
    matchRoots (sourceConj i) = targetConj (matchRoots i) := by
  let j := matchRoots.symm (targetConj (matchRoots i))
  have hj : matchRoots j = targetConj (matchRoots i) := matchRoots.apply_symm_apply _
  suffices he : sourceConj i = j by rw [he, hj]
  apply Classical.byContradiction
  intro hne
  have hfirst : ‖source (sourceConj i) - target (matchRoots j)‖ < radius := by
    rw [hs, hj, ht, ← map_sub, Complex.norm_conj]
    exact hclose i
  have hsecond := hclose j
  have htri := norm_add_le (source (sourceConj i) - target (matchRoots j))
    (target (matchRoots j) - source j)
  rw [sub_add_sub_cancel, norm_sub_rev (target (matchRoots j)) (source j)] at htri
  linarith [hsep _ _ hne]

/-- A real source root matches a real target root, provided the two factorizations
are conjugation invariant and the source roots remain separated. -/
theorem matching_real_root {ι κ : Type*} (source : ι → ℂ) (target : κ → ℂ)
    (matchRoots : ι ≃ κ) (sourceConj : ι → ι) (targetConj : κ → κ)
    (hs : ∀ i, source (sourceConj i) = conj (source i))
    (ht : ∀ j, target (targetConj j) = conj (target j)) (hinj : Function.Injective source)
    {radius : ℝ} (hclose : ∀ i, ‖source i - target (matchRoots i)‖ < radius)
    (hsep : ∀ i j, i ≠ j → 2 * radius ≤ ‖source i - source j‖) {i : ι}
    (hi : (source i).im = 0) : (target (matchRoots i)).im = 0 := by
  have he : sourceConj i = i := hinj <| (hs i).trans (Complex.ext (by simp) (by simp [hi]))
  have hc := matching_commutes_conjugation source target matchRoots sourceConj targetConj hs
    ht hclose hsep i
  rw [he] at hc
  have h := congrArg Complex.im ((congrArg target hc).trans (ht (matchRoots i)))
  rw [Complex.conj_im] at h
  linarith

/-- The perturbation of a root bounded by radius increases its magnitude by
at most radius and decreases any pairwise separation by at most twice radius. -/
theorem matching_radius_separation {ι κ : Type*} (source : ι → ℂ) (target : κ → ℂ)
    (matchRoots : ι ≃ κ) {radius B separation : ℝ}
    (hclose : ∀ i, ‖source i - target (matchRoots i)‖ < radius)
    (hB : ∀ i, ‖source i‖ ≤ B) (hsep : ∀ i j, i ≠ j → separation ≤ ‖source i - source j‖) :
    (∀ j, ‖target j‖ < B + radius) ∧
      ∀ j k, j ≠ k → separation - 2 * radius < ‖target j - target k‖ := by
  let f := matchRoots.symm
  have hf (j : κ) : ‖source (f j) - target j‖ < radius := by
    simpa only [f, Equiv.apply_symm_apply] using hclose (f j)
  constructor
  · intro j
    have h := norm_add_le (source (f j)) (target j - source (f j))
    rw [add_sub_cancel, norm_sub_rev (target j) (source (f j))] at h
    linarith [hB (f j), hf j]
  · intro j k hjk
    have h := norm_add_le (source (f j) - target j) (target j - source (f k))
    rw [sub_add_sub_cancel] at h
    have h' := norm_add_le (target j - target k) (target k - source (f k))
    rw [sub_add_sub_cancel, norm_sub_rev (target k) (source (f k))] at h'
    linarith [hf j, hf k, hsep (f j) (f k) (fun h => hjk (f.injective h))]

end PolynomialSystems
