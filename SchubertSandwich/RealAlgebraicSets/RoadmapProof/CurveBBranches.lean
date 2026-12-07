import SchubertSandwich.RealAlgebraicSets.RoadmapProof.CurveDesignBranches
import SchubertSandwich.PolynomialSystems.Elimination.ContinuousRealRootOrder

/-! # Continuous ordered real root branches

After removing a bounded set of complex cut points and the zeros of the leading coefficient, the
number of distinct complex roots is the sum of the degrees of the irreducible factors. On each
remaining real interval the real roots of the monic normalization are continuous ordered
branches.
-/

namespace RealAlgebraicSets.RoadmapProof

open Set Polynomial PolynomialSystems UniqueFactorizationMonoid

/-- The bound on the number of cuts in the cut lemma for polynomials of bidegree at most `D`. -/
def branchCutBound (D : ℕ) : ℕ :=
  (D + D) * (1 + (D + D) + (D + D)) * (D + (D + D) * D) + D

section ComplexCount

variable {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

/-- Over an algebraically closed field, at a parameter where every root of `E(t, ·)` is a simple
root
of exactly one of the factors in `F` and no leading coefficient vanishes, the number of distinct
roots of
`E(t, ·)` is the sum of the `Y`-degrees of the factors. -/
theorem card_roots_toFinset_eq_sum (E : Polynomial (Polynomial K))
    (F : Finset (Polynomial (Polynomial K))) (hF : ∀ r ∈ F, r ∣ E) (t : K)
    (hlc : E.leadingCoeff.eval t ≠ 0) (hlcF : ∀ r ∈ F, r.leadingCoeff.eval t ≠ 0)
    (huniq : ∀ u, E.evalEval t u = 0 → ∃ r ∈ F, r.evalEval t u = 0 ∧
      (derivative r).evalEval t u ≠ 0 ∧ ∀ r' ∈ F, r'.evalEval t u = 0 → r' = r) :
    (E.map (evalRingHom t)).roots.toFinset.card = ∑ r ∈ F, r.natDegree := by
  classical
  have hne : ∀ q : Polynomial (Polynomial K), q.leadingCoeff.eval t ≠ 0 →
      q.map (evalRingHom t) ≠ 0 := by
    intro q hq h
    have h1 := leadingCoeff_map_of_leadingCoeff_ne_zero (evalRingHom t) (p := q) hq
    rw [h, leadingCoeff_zero] at h1
    exact hq h1.symm
  have hrootE : ∀ r ∈ F, ∀ u, r.evalEval t u = 0 → E.evalEval t u = 0 := by
    intro r hr u hu
    obtain ⟨q, hq⟩ := hF r hr
    rw [hq, evalEval_mul, hu, zero_mul]
  have hset : (E.map (evalRingHom t)).roots.toFinset =
      F.biUnion (fun r => (r.map (evalRingHom t)).roots.toFinset) := by
    ext u
    simp only [Multiset.mem_toFinset, Finset.mem_biUnion, mem_roots', IsRoot.def,
      map_evalRingHom_eval]
    constructor
    · rintro ⟨-, hu⟩
      obtain ⟨r, hr, hru, -, -⟩ := huniq u hu
      exact ⟨r, hr, hne r (hlcF r hr), hru⟩
    · rintro ⟨r, hr, -, hru⟩
      exact ⟨hne E hlc, hrootE r hr u hru⟩
  have hdisj : (F : Set (Polynomial (Polynomial K))).PairwiseDisjoint
      (fun r => (r.map (evalRingHom t)).roots.toFinset) := by
    intro r hr r' hr' hrr'
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu hu'
    simp only [Multiset.mem_toFinset, mem_roots', IsRoot.def, map_evalRingHom_eval] at hu hu'
    obtain ⟨r0, -, -, -, h0⟩ := huniq u (hrootE r hr u hu.2)
    exact hrr' ((h0 r hr hu.2).trans (h0 r' hr' hu'.2).symm)
  have hcard : ∀ r ∈ F, (r.map (evalRingHom t)).roots.toFinset.card = r.natDegree := by
    intro r hr
    have hlr : (evalRingHom t) r.leadingCoeff ≠ 0 := hlcF r hr
    have hnd : (r.map (evalRingHom t)).roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro u
      rw [count_roots]
      by_contra hlt
      push Not at hlt
      obtain ⟨h0, h1⟩ := (one_lt_rootMultiplicity_iff_isRoot (hne r (hlcF r hr))).1 hlt
      rw [IsRoot.def, map_evalRingHom_eval] at h0
      rw [IsRoot.def, derivative_map, map_evalRingHom_eval] at h1
      obtain ⟨r0, -, -, hd, h0'⟩ := huniq u (hrootE r hr u h0)
      rw [← h0' r hr h0] at hd
      exact hd h1
    rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree,
      natDegree_map_of_leadingCoeff_ne_zero _ hlr]
  rw [hset, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl hcard

end ComplexCount

/-- Evaluating the complexification of a real polynomial at a real point. -/
theorem eval_map_ofReal (q : Polynomial ℝ) (x : ℝ) :
    (q.map Complex.ofRealHom).eval (x : ℂ) = ((q.eval x : ℝ) : ℂ) := by
  rw [eval_map, ← Complex.ofRealHom_eq_coe, eval₂_hom, Complex.ofRealHom_eq_coe]

/-- Specializing and then complexifying equals complexifying and then specializing. -/
theorem map_evalRingHom_map_ofReal (E : Polynomial (Polynomial ℝ)) (x : ℝ) :
    (E.map (evalRingHom x)).map Complex.ofRealHom =
      (E.map (mapRingHom Complex.ofRealHom)).map (evalRingHom (x : ℂ)) := by
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  exact RingHom.ext fun q => by
    simp only [RingHom.comp_apply, coe_evalRingHom, coe_mapRingHom, eval_map_ofReal,
      Complex.ofRealHom_eq_coe]

/-- **Cut lemma.** A nonzero real bivariate polynomial `E(t, y)` of bidegree at most `D` has a set
of at
most `branchCutBound D` cuts, off which its leading coefficient does not vanish, such that on
every open
interval avoiding the cuts the real roots of `E(t, ·)` are `n ≤ D` continuous strictly ordered
branches,
and every real root is a branch value. -/
theorem exists_real_root_branches (E : Polynomial (Polynomial ℝ)) (hE : E ≠ 0) {D : ℕ}
    (hd : E.natDegree ≤ D ∧ (Bivariate.swap E).natDegree ≤ D) :
    ∃ cuts : Finset ℝ, cuts.card ≤ branchCutBound D ∧
      (∀ t ∉ cuts, E.leadingCoeff.eval t ≠ 0) ∧
      ∀ {lo hi : ℝ}, lo < hi → Disjoint (Ioo lo hi) (cuts : Set ℝ) →
        ∃ (n : ℕ) (r : ℝ → Fin n → ℝ), n ≤ D ∧ (∀ i, ContinuousOn (fun t => r t i) (Ioo lo hi)) ∧
          ∀ t ∈ Ioo lo hi, StrictMono (r t) ∧ ∀ y, E.evalEval t y = 0 ↔ ∃ i, r t i = y := by
  classical
  let φ : Polynomial ℝ →+* Polynomial ℂ := mapRingHom Complex.ofRealHom
  have hφ : Function.Injective φ := Polynomial.map_injective _ Complex.ofReal_injective
  let Ec := E.map φ
  have hEc : Ec ≠ 0 := (Polynomial.map_ne_zero_iff hφ).2 hE
  have hcoef : ∀ i, (Ec.coeff i).natDegree = (E.coeff i).natDegree := fun i => by
    rw [coeff_map]
    exact natDegree_map_eq_of_injective Complex.ofReal_injective _
  have hdc : Ec.natDegree ≤ D ∧ (Bivariate.swap Ec).natDegree ≤ D :=
    ⟨(natDegree_map_eq_of_injective hφ E).le.trans hd.1, (natDegree_bivariate_swap_le_iff _ _).2
      fun i => (hcoef i).le.trans ((natDegree_bivariate_swap_le_iff E D).1 hd.2 i)⟩
  obtain ⟨Bad, hfin, hcard, hlead, huniq⟩ := exists_simple_factor_root_cuts Ec hEc hdc
  have hF : (bivariateIrreducibleFactors Ec).card ≤ D + D :=
    (card_normalizedFactors_le_bidegrees Ec hEc).trans (Nat.add_le_add hdc.1 hdc.2)
  have hFdvd : ∀ r ∈ bivariateIrreducibleFactors Ec, r ∣ Ec := fun r hr =>
    dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.1 hr)
  have hfinR : {t : ℝ | (t : ℂ) ∈ Bad}.Finite := hfin.preimage Complex.ofReal_injective.injOn
  have hlc0 : E.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hE
  let cuts := hfinR.toFinset ∪ E.leadingCoeff.roots.toFinset
  have hlcCut : ∀ t ∉ cuts, E.leadingCoeff.eval t ≠ 0 := by
    intro t ht h0
    apply ht (Finset.mem_union_right _ _)
    rw [Multiset.mem_toFinset, mem_roots hlc0]
    exact h0
  refine ⟨cuts, ?_, hlcCut, ?_⟩
  · have h1 : hfinR.toFinset.card ≤ Bad.ncard := by
      rw [← Set.ncard_eq_toFinset_card _ hfinR]
      exact Set.ncard_le_ncard_of_injOn (fun t : ℝ => (t : ℂ)) (fun _ ha => ha)
        Complex.ofReal_injective.injOn hfin
    have h2 : E.leadingCoeff.roots.toFinset.card ≤ D :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
        ((natDegree_bivariate_swap_le_iff E D).1 hd.2 _))
    have h3 : Bad.ncard ≤ (D + D) * (1 + (D + D) + (D + D)) * (D + (D + D) * D) :=
      hcard.trans (by gcongr)
    unfold branchCutBound
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (h1.trans h3) h2)
  intro lo hi hlohi hdisj
  have hoff : ∀ t ∈ Ioo lo hi, t ∉ cuts := fun t ht hc => Set.disjoint_left.1 hdisj ht hc
  have hlcT : ∀ t ∈ Ioo lo hi, E.leadingCoeff.eval t ≠ 0 := fun t ht => hlcCut t (hoff t ht)
  have hBadT : ∀ t ∈ Ioo lo hi, (t : ℂ) ∉ Bad := fun t ht hb =>
    hoff t ht (Finset.mem_union_left _ (hfinR.mem_toFinset.2 hb))
  let T := Ioo lo hi
  have : PreconnectedSpace T := Subtype.preconnectedSpace isPreconnected_Ioo
  let p : T → Polynomial ℝ := fun x => C (E.leadingCoeff.eval x.1)⁻¹ * E.map (evalRingHom x.1)
  have hlx : ∀ x : T, (evalRingHom x.1) E.leadingCoeff ≠ 0 := fun x => hlcT x.1 x.2
  have hdegx : ∀ x : T, (p x).natDegree = E.natDegree := fun x => by
    rw [natDegree_C_mul (inv_ne_zero (hlcT x.1 x.2)),
      natDegree_map_of_leadingCoeff_ne_zero _ (hlx x)]
  have hmonic : ∀ x : T, (p x).Monic := fun x => by
    apply monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ (hlx x), coe_evalRingHom]
    exact inv_mul_cancel₀ (hlcT x.1 x.2)
  have hcont : ∀ j ≤ E.natDegree, Continuous (fun x : T => (p x).coeff j) := fun j _ => by
    simp only [p, coeff_C_mul, coeff_map, coe_evalRingHom]
    exact (((Polynomial.continuous _).comp continuous_subtype_val).inv₀
      (fun x => hlcT x.1 x.2)).mul ((Polynomial.continuous _).comp continuous_subtype_val)
  have hcount : ∀ x : T, ((p x).map Complex.ofRealHom).roots.toFinset.card =
      ∑ r ∈ bivariateIrreducibleFactors Ec, r.natDegree := fun x => by
    simp only [p, Polynomial.map_mul, map_C, Complex.ofRealHom_eq_coe]
    rw [roots_C_mul _ (by exact_mod_cast inv_ne_zero (hlcT x.1 x.2)),
      map_evalRingHom_map_ofReal]
    refine card_roots_toFinset_eq_sum Ec _ hFdvd (x.1 : ℂ) ?_ (hlead _ (hBadT x.1 x.2)) ?_
    · rw [leadingCoeff_map_of_injective hφ, coe_mapRingHom, eval_map_ofReal]
      exact_mod_cast hlcT x.1 x.2
    · exact huniq _ (hBadT x.1 x.2)
  have hroot : ∀ x : T, ∀ y, (p x).IsRoot y ↔ E.evalEval x.1 y = 0 := fun x y => by
    rw [IsRoot.def, eval_mul, eval_C, map_evalRingHom_eval, mul_eq_zero,
      or_iff_right (inv_ne_zero (hlcT x.1 x.2))]
  let t₀ : T := ⟨(lo + hi) / 2, by constructor <;> linarith⟩
  obtain ⟨N, roots, hrc, hmono, hiff⟩ := exists_continuous_real_root_order p hmonic hdegx hcont
    (fun x y => (hcount x).trans (hcount y).symm) t₀
  let r : ℝ → Fin N → ℝ := fun t i => if h : t ∈ Ioo lo hi then roots ⟨t, h⟩ i else 0
  have hr : ∀ x : T, r x.1 = roots x := fun x => funext fun i => by
    have hx : x.1 ∈ Ioo lo hi := x.2
    change (if h : x.1 ∈ Ioo lo hi then roots ⟨x.1, h⟩ i else 0) = roots x i
    split_ifs
    rfl
  refine ⟨N, r, ?_, fun i => ?_, fun t ht => ?_⟩
  · have hle : (Finset.univ : Finset (Fin N)).card ≤ (p t₀).roots.toFinset.card :=
      Finset.card_le_card_of_injOn (fun i => roots t₀ i)
        (fun i _ => Multiset.mem_toFinset.2 ((mem_roots (hmonic t₀).ne_zero).2
          ((hiff t₀ _).2 ⟨i, rfl⟩))) ((hmono t₀).injective.injOn)
    rw [Finset.card_univ, Fintype.card_fin] at hle
    exact hle.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      ((hdegx t₀).le.trans hd.1)))
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (Ioo lo hi).domRestrict (fun t => r t i) = fun x : T => roots x i :=
      funext fun x => by simp only [domRestrict_apply, hr x]
    rw [this]
    exact hrc i
  · have h := hr ⟨t, ht⟩
    simp only at h
    rw [h]
    refine ⟨hmono _, fun y => ?_⟩
    rw [← hroot ⟨t, ht⟩ y]
    exact hiff _ y

end RealAlgebraicSets.RoadmapProof
