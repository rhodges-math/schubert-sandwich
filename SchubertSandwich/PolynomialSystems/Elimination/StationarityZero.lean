import SchubertSandwich.PolynomialSystems.Elimination.StationarityPolynomial
import SchubertSandwich.PolynomialSystems.Elimination.GramRank

/-! # Real zeros of the stationarity polynomial -/

namespace PolynomialSystems

open MvPolynomial Matrix
open scoped Classical

variable {σ ι : Type*} [Fintype σ]

/-- The stationarity polynomial is everywhere nonnegative over the reals. -/
theorem stationarityPolynomial_nonneg (f : MvPolynomial σ ℝ) (g : ι → MvPolynomial σ ℝ)
    (D : Finset ι) (x : σ → ℝ) : 0 ≤ aeval x (stationarityPolynomial f g D) := by
  rw [aeval_stationarityPolynomial]
  let M := activeGradientMatrix f g D x
  have h₁ : 0 ≤ (M * M.transpose).det := gram_det_nonneg M
  have h₂ : 0 ≤ ∑ i ∈ D, (aeval x (g i)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg (aeval x (g i))
  change 0 ≤ (M * M.transpose).det + ∑ i ∈ D, (aeval x (g i)) ^ 2
  exact add_nonneg h₁ h₂

/-- At a real zero all active constraints vanish and every maximal gradient minor
is zero. -/
theorem stationarityPolynomial_zero_spec (f : MvPolynomial σ ℝ) (g : ι → MvPolynomial σ ℝ)
    (D : Finset ι) (x : σ → ℝ) (hx : aeval x (stationarityPolynomial f g D) = 0) :
    (∀ i ∈ D, aeval x (g i) = 0) ∧
      ∀ cols : Option {i // i ∈ D} → σ, ((activeGradientMatrix f g D x).submatrix id cols).det = 0
        := by
  let M := activeGradientMatrix f g D x
  let theSum := ∑ i ∈ D, (aeval x (g i)) ^ 2
  have hnonneg : 0 ≤ theSum := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [aeval_stationarityPolynomial, show activeGradientMatrix f g D x = M from rfl] at hx
  have he : (M * M.transpose).det + theSum = 0 := hx
  obtain ⟨hdet, hsum⟩ := (add_eq_zero_iff_of_nonneg (gram_det_nonneg M) hnonneg).mp he
  refine ⟨fun i hi => ?_, fun cols => maximalMinor_det_zero_of_gram_det_zero M hdet cols⟩
  change ∑ j ∈ D, (aeval x (g j)) ^ 2 = 0 at hsum
  have hs := (Finset.sum_eq_zero_iff_of_nonneg fun j (_ : j ∈ D) => sq_nonneg (aeval x (g j))).mp
    hsum i hi
  exact sq_eq_zero_iff.mp hs

end PolynomialSystems
