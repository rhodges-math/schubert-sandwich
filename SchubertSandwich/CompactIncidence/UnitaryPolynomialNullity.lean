import SchubertSandwich.CompactIncidence.UnitaryZariskiNullity

/-! # Polynomial exceptional sets are null on the whole unitary target

Nonzero entry polynomials have null proper loci by the compact-group
argument. Any proper Zariski-closed subset of invertible pairs is contained
in one nonzero entry-polynomial zero set.
-/

noncomputable section

namespace CompactIncidence

open MeasureTheory MeasureTheory.Measure AnalyticNullSets Set
open scoped Classical Matrix.Norms.Frobenius

/-- A nonzero entry polynomial vanishes on a null subset of the entire unitary
target for every left-invariant s-finite measure. -/
theorem measure_unitaryPair_polynomial_zero {n : ℕ} (hn : 0 < n)
    (μ : Measure (UnitaryPair n)) [SFinite μ] [IsMulLeftInvariant μ]
    {p : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ} (hp : p ≠ 0) :
    μ {G : UnitaryPair n | MvPolynomial.eval (matrixPairEntries (G.1.val, G.2.val)) p = 0} =
      0 := by
  let P : (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) → ℂ :=
    fun M => MvPolynomial.eval (matrixPairEntries M) p
  have hP : AnalyticOnNhd ℂ P univ :=
    AnalyticOnNhd.eval_continuousLinearMap (matrixPairEntries (ι := Fin n)) p
  obtain ⟨A, _, B, _, hvalue⟩ := exists_unitary_pair_eval_ne_zero hp
  exact measure_unitaryPair_entire_zero hn μ hP ⟨(A, B), hvalue⟩

/-- The Zariski-closed locus of a family of entry polynomials, restricted to invertible pairs. -/
def matrixPairZariskiLocus {n : ℕ}
    (S : Set (MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ)) :
    Set (Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :=
  {G | ∀ p ∈ S, MvPolynomial.eval (matrixPairEntries (G.1.val, G.2.val)) p = 0}

/-- A proper Zariski-closed locus of invertible pairs has unitary Haar measure zero. -/
theorem measure_unitaryPair_zariskiLocus {n : ℕ} (hn : 0 < n)
    (μ : Measure (UnitaryPair n)) [SFinite μ] [IsMulLeftInvariant μ]
    (S : Set (MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ))
    (hproper : matrixPairZariskiLocus S ≠ univ) :
    μ {G : UnitaryPair n | (Unitary.toUnits G.1, Unitary.toUnits G.2) ∈
      matrixPairZariskiLocus S} = 0 := by
  have hnot : ¬ ∀ H, H ∈ matrixPairZariskiLocus S := fun h =>
    hproper (Set.eq_univ_of_forall h)
  obtain ⟨H, hH⟩ := Classical.not_forall.mp hnot
  change ¬ ∀ p ∈ S, MvPolynomial.eval (matrixPairEntries (H.1.val, H.2.val)) p = 0 at hH
  obtain ⟨p, hp⟩ := Classical.not_forall.mp hH
  have hmem : p ∈ S := by
    by_contra h
    exact hp (fun hp' => (h hp').elim)
  have hne : p ≠ 0 := by
    intro h
    subst p
    exact hp (fun _ => map_zero _)
  apply measure_mono_null ?_ (measure_unitaryPair_polynomial_zero hn μ hne)
  intro G hG
  exact hG p hmem

/-- Almost every unitary pair avoids any nonzero matrix-entry polynomial. -/
theorem ae_unitaryPair_polynomial_ne {n : ℕ} (hn : 0 < n)
    (μ : Measure (UnitaryPair n)) [SFinite μ] [IsMulLeftInvariant μ]
    {p : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ} (hp : p ≠ 0) :
    ∀ᵐ G : UnitaryPair n ∂μ,
      MvPolynomial.eval (matrixPairEntries (G.1.val, G.2.val)) p ≠ 0 := by
  rw [ae_iff]
  simpa only [not_not] using measure_unitaryPair_polynomial_zero hn μ hp

end CompactIncidence
