import SchubertSandwich.PolynomialSystems.Roadmaps.BranchSignCells
import SchubertSandwich.PolynomialSystems.Roadmaps.ContinuousBranchSigns
import SchubertSandwich.RealAlgebraicSets.Roadmaps.SmoothAlgebraicBranch
import SchubertSandwich.RealAlgebraicSets.Roadmaps.ThomArcGraph

/-! # Selecting a smooth signed branch from one coordinate equation -/

namespace RealAlgebraicSets

open Set Polynomial PolynomialSystems UniqueFactorizationMonoid

/-- A polynomial bound on the cuts used to select a smooth coordinate branch. -/
def coordinateBranchCutBound (D : ℕ) : ℕ :=
  (D + D) * (1 + (D + D) + (D + D) * (D + 1)) * (D + (D + D) * D)

/-- On each interval avoiding a bounded set of cuts, the coordinate
function lies on a single irreducible factor, has a fixed Thom encoding,
and is continuously differentiable. -/
theorem exists_signed_coordinate_branch_cuts (p : Polynomial (Polynomial ℝ)) (hp : p ≠ 0)
    {D : ℕ} (hd : p.natDegree ≤ D ∧ (Bivariate.swap p).natDegree ≤ D) :
    ∃ B : Set ℝ, B.Finite ∧ B.ncard ≤ coordinateBranchCutBound D ∧
      ∀ {a b : ℝ}, a < b → Disjoint (Ioo a b) B →
        ∀ (u : ℝ → ℝ), ContinuousOn u (Ioo a b) → (∀ t ∈ Ioo a b, p.evalEval t (u t) = 0) →
        ∃ (r : Polynomial (Polynomial ℝ)) (σ : Fin (D + 1) → SignType),
          r.natDegree ≤ D ∧ (∀ j, (r.coeff j).natDegree ≤ D) ∧
          (∀ t ∈ Ioo a b, r.map (evalRingHom t) ≠ 0) ∧
          (∀ t ∈ Ioo a b, r.evalEval t (u t) = 0) ∧
          (∀ t ∈ Ioo a b, ∀ j : Fin (D + 1), SignType.sign (((derivative^[j.val]) r).evalEval t
            (u t)) =
            σ j) ∧ ContDiffOn ℝ 1 u (Ioo a b) := by
  classical
  let F := bivariateIrreducibleFactors p
  have hfactor (r : F) : r.val ∣ p :=
    dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp r.property)
  have houter (r : F) : r.val.natDegree ≤ D := (natDegree_le_of_dvd (hfactor r) hp).trans hd.1
  have hinner (r : F) (i : ℕ) : (r.val.coeff i).natDegree ≤ D :=
    coeff_natDegree_le_of_dvd (hfactor r) hp ((natDegree_bivariate_swap_le_iff p D).mp hd.2) i
  let test (i : F × Fin (D + 1)) := (derivative^[i.2.val]) i.1.val
  have htest (i : F × Fin (D + 1)) : (test i).natDegree ≤ D ∧ (Bivariate.swap (test i)).natDegree ≤
    D :=
    ⟨(iterateDerivative_degree_le _ _).trans (houter i.1),
      (natDegree_bivariate_swap_le_iff _ D).mpr (iterateDerivative_coefficient_degree_le _
        (hinner i.1) _)⟩
  obtain ⟨B, hB, hbound, hroot, hlead, htestzero⟩ := exists_branch_sign_cuts p hp test hd htest
  refine ⟨B, hB, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin] at hbound
    have hc : Fintype.card F ≤ D + D := by
      have h := (card_normalizedFactors_le_bidegrees p hp).trans (Nat.add_le_add hd.1 hd.2)
      simpa [F] using h
    exact hbound.trans (by unfold coordinateBranchCutBound; gcongr)
  · intro a b hab hdisj u hu hpu
    let S := Ioo a b
    let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
    obtain ⟨c, hc⟩ := nonempty_Ioo.mpr hab
    let c₀ : S := ⟨c, hc⟩
    have hnot (t : S) : t.val ∉ B := fun h => Set.disjoint_left.mp hdisj t.property h
    have htestContinuous (q : Polynomial (Polynomial ℝ)) :
        Continuous (fun t : S => q.evalEval t.val (u t.val)) := by
      have h : ContinuousOn (fun t : ℝ => q.evalEval t (u t)) S := by
        intro t ht
        exact (continuousAt_evalEval continuousAt_id
          ((hu t ht).continuousAt (isOpen_Ioo.mem_nhds ht)) q).continuousWithinAt
      exact continuousOn_iff_continuous_domRestrict.mp h
    let f (r : F) (t : S) := r.val.evalEval t.val (u t.val)
    have huniq (t : S) : ∃! r : F, f r t = 0 := hroot t.val (hnot t) (u t.val) (hpu _ t.property)
    obtain ⟨r, hr, _⟩ := huniq c₀
    have hrall : ∀ t : S, f r t = 0 :=
      zero_test_constant_of_unique f (fun q => htestContinuous q.val)
        (fun t => (huniq t).exists) (fun t _ _ h₁ h₂ => (huniq t).unique h₁ h₂) c₀ r hr
    have hmap (t : S) : r.val.map (evalRingHom t.val) ≠ 0 := by
      intro h
      have hzero := congrArg (fun q : Polynomial ℝ => q.coeff r.val.natDegree) h
      change (r.val.map (evalRingHom t.val)).coeff r.val.natDegree = (0 : Polynomial ℝ).coeff _
        at hzero
      rw [coeff_map, coeff_zero] at hzero
      exact hlead t.val (hnot t) r hzero
    have hdeg : r.val.natDegree ≠ 0 := by
      intro h
      have he := hrall c₀
      change r.val.evalEval c (u c) = 0 at he
      rw [eq_C_of_natDegree_eq_zero h, evalEval_C] at he
      exact hlead c (hnot c₀) r (by simpa only [leadingCoeff, h] using he)
    have hsign (j : Fin (D + 1)) (t : S) :
        SignType.sign ((test (r, j)).evalEval t.val (u t.val)) =
          SignType.sign ((test (r, j)).evalEval c (u c)) := by
      by_cases h : r.val ∣ test (r, j)
      · have hzero (s : S) : (test (r, j)).evalEval s.val (u s.val) = 0 := by
          have hdv := evalEval_dvd s.val (u s.val) h
          change r.val.evalEval s.val (u s.val) ∣ _ at hdv
          have he : r.val.evalEval s.val (u s.val) = 0 := hrall s
          rwa [he, zero_dvd_iff] at hdv
        rw [hzero t, hzero c₀]
      · exact sign_constant_of_continuous_nonzero _ (htestContinuous (test (r, j)))
          (fun s => htestzero r (r, j) h s.val (hnot s) (u s.val) (hrall s)) t c₀
    have hone : 1 < D + 1 := by have := houter r; omega
    let j : Fin (D + 1) := ⟨1, hone⟩
    have hj : test (r, j) = r.val.derivative := rfl
    have hn : ¬r.val ∣ test (r, j) := by
      rw [hj]
      intro h
      exact (not_le_of_gt (natDegree_derivative_lt hdeg))
        (natDegree_le_of_dvd h (derivative_ne_zero.mpr hdeg))
    exact ⟨r.val, fun l => SignType.sign ((test (r, l)).evalEval c (u c)), houter r, hinner r,
      fun t ht => hmap ⟨t, ht⟩, fun t ht => hrall ⟨t, ht⟩, fun t ht l => hsign l ⟨t, ht⟩,
      contDiffOn_one_of_simple_bivariate_roots _ u hu (fun t ht => hrall ⟨t, ht⟩) (fun t ht => by
        rw [← hj]
        exact htestzero r (r, j) hn t (hnot ⟨t, ht⟩) (u t) (hrall ⟨t, ht⟩))⟩

end RealAlgebraicSets
