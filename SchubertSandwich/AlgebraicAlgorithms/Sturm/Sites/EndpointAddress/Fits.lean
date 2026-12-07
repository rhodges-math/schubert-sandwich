import SchubertSandwich.AlgebraicAlgorithms.Algebra.Augmented.BlockState
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Preprocess.Accept
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.RootTestFamily

/-! # Degree bounds for the preprocessing and endpoint branches -/

namespace PolynomialSystems

open Polynomial RelativizedClasses MvPolynomial

/-- Both specialized endpoint rows fit the same degree box as the valid preprocessing record. -/
theorem SymbolicSturmRow.tarskiEndpointDegrees_fit {K : Type*} [CommRing K] (f : K →+* ℝ)
    (p g : Polynomial K) {cap : ℕ} (hcap : 0 < cap) (hp : p.map f ≠ 0)
    (hFit : (tarskiTags (p.map f) (g.map f)).Fits cap) :
    let a := ofPolynomial p
    let b := ofPolynomial g
    let tags := tarskiTags (p.map f) (g.map f)
    ((a.tarskiFirst b tags).specialize f).natDegree < cap ∧
      ((a.tarskiSecond b tags).specialize f).natDegree < cap := by
  intro a b tags
  have ha : f a.denominator ≠ 0 := by change f 1 ≠ 0; rw [map_one]; exact one_ne_zero
  have hb : f b.denominator ≠ 0 := by change f 1 ≠ 0; rw [map_one]; exact one_ne_zero
  have hA : a.specialize f = p.map f := specialize_ofPolynomial f p
  have hB : b.specialize f = g.map f := specialize_ofPolynomial f g
  have h0 : a.specialize f ≠ 0 := hA.symm ▸ hp
  have hL := tarskiFirst_spec f a b ha hb h0
  have hR := tarskiSecond_spec f a b ha hb h0
  dsimp only at hL hR
  rw [hA, hB] at hL hR
  let P := determinantNonzeroTestPart (determinantSquarefreePart (p.map f)) (g.map f)
  have hFirst : P.natDegree < cap := hFit.2.2.2.2.2.2.1
  constructor
  · exact (congrArg Polynomial.natDegree hL.2).symm ▸ hFirst
  · change ((a.tarskiSecond b (tarskiTags (p.map f) (g.map f))).specialize f).natDegree < cap
    rw [hR.2, determinantPolynomialRemainder_eq]
    change (P.derivative * g.map f % P).natDegree < cap
    by_cases hr : P.derivative * g.map f % P = 0
    · rw [hr, natDegree_zero]
      exact hcap
    · have hP : P ≠ 0 := by
        intro hz
        exact hr (by simp [hz])
      exact (natDegree_lt_natDegree hr (degree_mod_lt _ hP)).trans hFirst

/-- The real specialization selects a preprocessing record in the numerical tag box. -/
theorem samplingTarskiTags_fit {K : Type*} [CommRing K] {m n d : ℕ}
    (f : K →+* ℝ) (g : Fin m → MvPolynomial (Fin n) K) (s : SamplingShape m n d)
    (query : Fin (sparseSturmQueryCount (sparseProjectionTestCount m n d) (sampleFactorBound n d)))
    (hp : (sampleParameterPolynomial g s).map f ≠ 0) :
    (SymbolicSturmRow.tarskiTags ((sampleParameterPolynomial g s).map f)
      ((samplingRootSparsePolynomial g s query).map f)).Fits (2 ^ samplingTarskiAddressExponent
        n d) := by
  have hProduct : (samplingRootSparsePolynomial g s query).natDegree ≤
      sparseSturmSupport (sampleFactorBound n d) * (2 * sampleTestDegreeBound n d) :=
    sparseSturmPolynomial_degree_le _ _
      (fun i => samplingRootTestPolynomial_degree_le g s ((samplingSparseTestOrdinal m n
        d).index.symm i))
  exact SymbolicSturmRow.tarskiTags_fits hp (Polynomial.natDegree_map_le.trans
    (sampleParameterPolynomial_degree_le g s)) (Polynomial.natDegree_map_le.trans hProduct)
    (samplingTarskiDegreeBound_lt n d)

end PolynomialSystems
