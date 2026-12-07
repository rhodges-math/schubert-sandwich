import SchubertSandwich.PolynomialSystems.Elimination.SylvesterGcdRank
import SchubertSandwich.PolynomialSystems.Elimination.GramPolynomialRank

/-! # Polynomial rank tests for the projection of coefficient strata -/

namespace PolynomialSystems

open Polynomial Matrix

variable {R : Type*} [CommRing R]

/-- A projected rank test is one characteristic coefficient of the Gram
matrix of a chosen Sylvester block. All sizes can be prepared in parallel. -/
noncomputable def sylvesterGramCoeff (p q : Polynomial R) (m n k : ℕ) : R :=
  let A := p.sylvester q m n
  ((A.transpose * A).charpoly).coeff k

/-- Building the rank tests commutes with coefficient specialization. -/
theorem map_sylvesterGramCoeff {S : Type*} [CommRing S] (φ : R →+* S)
    (p q : Polynomial R) (m n k : ℕ) :
    φ (sylvesterGramCoeff p q m n k) = sylvesterGramCoeff (p.map φ) (q.map φ) m n k := by
  let A := p.sylvester q m n
  change φ ((A.transpose * A).charpoly.coeff k) = _
  rw [← Polynomial.coeff_map, ← Matrix.charpoly_map, Matrix.map_mul, Matrix.transpose_map]
  simp only [sylvesterGramCoeff, Polynomial.sylvester_map_map, RingHom.mapMatrix_apply, A]

/-- At the degrees, the first nonzero Gram test is at the gcd degree. -/
theorem sylvesterGramCoeff_first_nonzero (p q : Polynomial ℝ) (hp : p ≠ 0) (hq : q ≠ 0) :
    let g := (EuclideanDomain.gcd p q).natDegree
    sylvesterGramCoeff p q p.natDegree q.natDegree g ≠ 0 ∧
      ∀ k < g, sylvesterGramCoeff p q p.natDegree q.natDegree k = 0 := by
  let A := p.sylvester q p.natDegree q.natDegree
  let T := (A.transpose * A).charpoly
  have hD := gram_trailing_degree_real A
  rw [Fintype.card_fin, rank_sylvester_eq_sub_gcdDegree p q hp hq,
    Nat.sub_sub_self (le_trans (natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left _ _) hp)
      (Nat.le_add_right _ _))] at hD
  change T.natTrailingDegree = _ at hD
  have hT : T ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  refine ⟨?_, fun k hk => ?_⟩
  · change T.coeff _ ≠ 0
    rw [← hD]
    exact fun he => hT (Polynomial.trailingCoeff_eq_zero.mp he)
  · change T.coeff k = 0
    apply Polynomial.coeff_eq_zero_of_lt_natTrailingDegree
    rwa [hD]

/-- Matching coefficient vanishing and the Gram rank tests at all degrees
fixes the degree of the common factors, including zero test polynomials. -/
theorem gcdDegree_eq_of_rankTests (p q p' q' : Polynomial ℝ)
    (hp : p ≠ 0) (hp' : p' ≠ 0) (hP : p.natDegree = p'.natDegree)
    (hQ : q.natDegree = q'.natDegree) (hQ₀ : q = 0 ↔ q' = 0)
    (hTest : ∀ k ≤ p.natDegree + q.natDegree,
      sylvesterGramCoeff p q p.natDegree q.natDegree k = 0 ↔
        sylvesterGramCoeff p' q' p'.natDegree q'.natDegree k = 0) :
    (EuclideanDomain.gcd p q).natDegree = (EuclideanDomain.gcd p' q').natDegree := by
  by_cases hq : q = 0
  · rw [hq, hQ₀.mp hq, EuclideanDomain.gcd_zero_right, EuclideanDomain.gcd_zero_right, hP]
  have hq' : q' ≠ 0 := fun he => hq (hQ₀.mpr he)
  have L := sylvesterGramCoeff_first_nonzero p q hp hq
  have R := sylvesterGramCoeff_first_nonzero p' q' hp' hq'
  dsimp only at L R
  have hL : (EuclideanDomain.gcd p q).natDegree ≤ p.natDegree + q.natDegree :=
    (natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left _ _) hp).trans (Nat.le_add_right _ _)
  have hR : (EuclideanDomain.gcd p' q').natDegree ≤ p.natDegree + q.natDegree := by
    rw [hP, hQ]
    exact (natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left _ _) hp').trans (Nat.le_add_right _ _)
  exact le_antisymm
    (le_of_not_gt fun h => R.1 ((hTest _ hR).mp (L.2 _ h)))
    (le_of_not_gt fun h => L.1 ((hTest _ hL).mpr (R.2 _ h)))

end PolynomialSystems
