import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Algebra.Polynomial.Roots

/-! # Finite closed sets of scalar pencil values -/

namespace SchubertIntersections

/-- A proper closed subset of the affine line contains only finitely many evaluation points. -/
theorem finite_evaluation_points_of_closed {K : Type*} [Field K]
    (Z : Set (PrimeSpectrum (Polynomial K))) (hclosed : IsClosed Z) (hproper : Z ≠ Set.univ) :
    {t : K | PrimeSpectrum.comap (Polynomial.evalRingHom t) (⊥ : PrimeSpectrum K) ∈ Z}.Finite := by
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Z).mp hclosed
  have hIne : I ≠ ⊥ := by
    intro hi
    apply hproper
    rw [hI, hi, PrimeSpectrum.zeroLocus_bot]
  obtain ⟨p, hp, hpne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIne
  apply (Polynomial.finite_setOfPred_isRoot hpne).subset
  intro t ht
  have hz : PrimeSpectrum.comap (Polynomial.evalRingHom t) (⊥ : PrimeSpectrum K) ∈
      PrimeSpectrum.zeroLocus I := hI ▸ ht
  have hm := (PrimeSpectrum.mem_zeroLocus _ _).mp hz hp
  exact Ideal.mem_bot.mp (show Polynomial.eval t p ∈ (⊥ : Ideal K) from hm)

end SchubertIntersections
