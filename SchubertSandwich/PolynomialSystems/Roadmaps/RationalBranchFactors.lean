import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! # Removing denominator factors from rational branch equations -/

namespace PolynomialSystems

open Polynomial UniqueFactorizationMonoid

variable {K : Type*} [Field K]

private theorem isCoprime_multiset_prod {R : Type*} [CommSemiring R]
    (factors : Multiset R) (right : R) (h : ∀ p ∈ factors, IsCoprime p right) :
    IsCoprime factors.prod right := by
  induction factors using Multiset.induction_on with
  | empty => rw [Multiset.prod_zero]; exact isCoprime_one_left
  | cons p s ih =>
    rw [Multiset.prod_cons]
    exact (h p (Multiset.mem_cons_self _ _)).mul_left <|
      ih (fun q hq => h q (Multiset.mem_cons_of_mem hq))

/-- Distinct irreducible factors stay coprime after passing to the
coefficient fraction field. -/
theorem isCoprime_fraction_map_of_irreducible {R : Type*} [CommRing R] [IsDomain R]
    [IsGCDMonoid R] {p q : Polynomial R} (hp : Irreducible p) (hn : ¬p ∣ q) :
    IsCoprime (p.map (algebraMap R (FractionRing R))) (q.map (algebraMap R (FractionRing R))) := by
  by_cases hdeg : p.natDegree = 0
  · have hnonzero : p.coeff 0 ≠ 0 := by
      rw [← hdeg, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hp.ne_zero
    obtain ⟨r, hr, hpr⟩ : ∃ r, r ≠ 0 ∧ p = C r :=
      ⟨p.coeff 0, hnonzero, eq_C_of_natDegree_eq_zero hdeg⟩
    rw [hpr, map_C]
    have hr' : algebraMap R (FractionRing R) r ≠ 0 := by
      intro h
      exact hr ((IsFractionRing.injective R (FractionRing R))
        (h.trans (map_zero (algebraMap R (FractionRing R))).symm))
    have hu : IsUnit (C (algebraMap R (FractionRing R) r) : Polynomial (FractionRing R)) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr hr')
    obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp hu
    exact ⟨a, 0, by simpa [mul_comm] using ha⟩
  · have hprim := hp.isPrimitive hdeg
    have hf : Irreducible (p.map (algebraMap R (FractionRing R))) :=
      hprim.irreducible_iff_irreducible_map_fraction_map.mp hp
    apply (hf.coprime_iff_not_dvd).2
    exact fun h => hn (hprim.dvd_of_fraction_map_dvd_fraction_map h)

end PolynomialSystems
