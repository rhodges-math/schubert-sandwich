import SchubertSandwich.RealAlgebraicSets.RoadmapProof.CurveBBranches
import Mathlib.Topology.Order.ExtendFrom
import Mathlib.RingTheory.Polynomial.Content

/-! # Closure of branches of primitive polynomial equations

A bounded continuous root branch of a primitive bivariate equation has a one-sided limit at each
endpoint, because the specialized equation there has finitely many roots. For each non-root, the
branch stays on one side of that value near the endpoint. The continuous extension still
satisfies the equation.
-/

namespace RealAlgebraicSets.RoadmapProof

open Set Polynomial PolynomialSystems Filter Topology

/-- A primitive bivariate polynomial does not vanish identically on any vertical line. -/
theorem map_evalRingHom_ne_zero_of_isPrimitive {E : Polynomial (Polynomial ℝ)}
    (hE : E.IsPrimitive) (a : ℝ) : E.map (evalRingHom a) ≠ 0 := by
  intro h
  have hdvd : C (X - C a) ∣ E := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [dvd_iff_isRoot, IsRoot.def]
    have := congrArg (fun q => q.coeff i) h
    simpa [coeff_map] using this
  exact not_isUnit_X_sub_C a (hE _ hdvd)

/-- A continuous function on a preconnected set that misses a value stays on one side of it. -/
theorem lt_or_gt_on_of_ne {S : Set ℝ} (hS : IsPreconnected S) {g : ℝ → ℝ}
    (hg : ContinuousOn g S) {w : ℝ} (hw : ∀ t ∈ S, g t ≠ w) :
    (∀ t ∈ S, g t < w) ∨ ∀ t ∈ S, w < g t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨a, ha, hga⟩, ⟨b, hb, hgb⟩⟩ := hcon
  obtain ⟨c, hc, hgc⟩ := hS.intermediate_value hb ha hg ⟨hgb, hga⟩
  exact hw c hc hgc

/-- Near a point `a`, along a filter with a basis of preconnected sets, a continuous root branch
of `E`
stays eventually on one side of every value `w` with `E(a, w) ≠ 0`. -/
theorem eventually_lt_or_gt_of_root {l : Filter ℝ} {a : ℝ} (hla : l ≤ 𝓝 a)
    (hbasis : ∀ s ∈ l, ∃ S ∈ l, S ⊆ s ∧ IsPreconnected S) {U : Set ℝ} (hU : U ∈ l)
    {g : ℝ → ℝ} (hg : ContinuousOn g U) (E : Polynomial (Polynomial ℝ))
    (hroot : ∀ t ∈ U, E.evalEval t (g t) = 0) {w : ℝ} (hw : E.evalEval a w ≠ 0) :
    (∀ᶠ t in l, g t < w) ∨ ∀ᶠ t in l, w < g t := by
  have hcont : Continuous fun t => E.evalEval t w := Polynomial.continuous _
  have hev : ∀ᶠ t in l, E.evalEval t w ≠ 0 := hla (hcont.continuousAt.eventually_ne hw)
  obtain ⟨S, hSl, hSs, hSc⟩ := hbasis _ (inter_mem hU hev)
  have hne : ∀ t ∈ S, g t ≠ w := by
    intro t ht hgt
    apply (hSs ht).2
    rw [← hgt]
    exact hroot t (hSs ht).1
  rcases lt_or_gt_on_of_ne hSc (hg.mono fun t ht => (hSs ht).1) hne with h | h
  · exact Or.inl (mem_of_superset hSl fun t ht => h t ht)
  · exact Or.inr (mem_of_superset hSl fun t ht => h t ht)

/-- A bounded function that eventually stays on one side of every value outside a finite set
converges. -/
theorem exists_tendsto_of_eventually_lt_or_gt {l : Filter ℝ} [l.NeBot] {g : ℝ → ℝ} {B : ℝ}
    (hb : ∀ᶠ t in l, |g t| ≤ B) {Z : Set ℝ} (hZ : Z.Finite)
    (hdich : ∀ w ∉ Z, (∀ᶠ t in l, g t < w) ∨ ∀ᶠ t in l, w < g t) :
    ∃ c, Tendsto g l (𝓝 c) := by
  let A := {w : ℝ | ∀ᶠ t in l, g t < w}
  have hAne : A.Nonempty := ⟨B + 1, hb.mono fun t ht => by
    have := (abs_le.1 ht).2
    linarith⟩
  have hAbdd : BddBelow A := ⟨-B, fun w hw => by
    obtain ⟨t, ht1, ht2⟩ := (Filter.Eventually.and hw hb).exists
    have := (abs_le.1 ht2).1
    linarith⟩
  refine ⟨sInf A, tendsto_order.2 ⟨fun a ha => ?_, fun b hb' => ?_⟩⟩
  · obtain ⟨w, ⟨haw, hwc⟩, hwZ⟩ := ((Ioo_infinite ha).sdiff hZ).nonempty
    rcases hdich w hwZ with h | h
    · exact absurd (show w ∈ A from h) (notMem_of_lt_csInf hwc hAbdd)
    · exact h.mono fun t ht => haw.trans ht
  · obtain ⟨w, hwA, hwb⟩ := exists_lt_of_csInf_lt hAne hb'
    exact Filter.Eventually.mono hwA fun t ht => ht.trans hwb

/-- A bounded continuous root branch of `E` converges at a point `a` where `E(a, ·) ≢ 0`, along any
nontrivial filter with a basis of preconnected sets. -/
theorem exists_tendsto_of_root {l : Filter ℝ} [l.NeBot] {a : ℝ} (hla : l ≤ 𝓝 a)
    (hbasis : ∀ s ∈ l, ∃ S ∈ l, S ⊆ s ∧ IsPreconnected S) {U : Set ℝ} (hU : U ∈ l)
    {g : ℝ → ℝ} (hg : ContinuousOn g U) {B : ℝ} (hb : ∀ t ∈ U, |g t| ≤ B)
    (E : Polynomial (Polynomial ℝ)) (hEa : E.map (evalRingHom a) ≠ 0)
    (hroot : ∀ t ∈ U, E.evalEval t (g t) = 0) :
    ∃ c, Tendsto g l (𝓝 c) := by
  refine exists_tendsto_of_eventually_lt_or_gt (mem_of_superset hU hb)
    (finite_setOfPred_isRoot hEa) fun w hw => eventually_lt_or_gt_of_root hla hbasis hU hg E hroot
      ?_
  intro h
  apply hw
  change IsRoot _ w
  rw [IsRoot.def, map_evalRingHom_eval]
  exact h

/-- Open intervals beginning at the point form its right-hand basis. -/
theorem nhdsGT_preconnected_basis (a : ℝ) :
    ∀ s ∈ 𝓝[>] a, ∃ S ∈ 𝓝[>] a, S ⊆ s ∧ IsPreconnected S := by
  intro s hs
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hs
  exact ⟨Ioo a u, Ioo_mem_nhdsGT hu, hsub, isPreconnected_Ioo⟩

/-- Open intervals ending at the point form its left-hand basis. -/
theorem nhdsLT_preconnected_basis (a : ℝ) :
    ∀ s ∈ 𝓝[<] a, ∃ S ∈ 𝓝[<] a, S ⊆ s ∧ IsPreconnected S := by
  intro s hs
  obtain ⟨u, hu, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hs
  exact ⟨Ioo u a, Ioo_mem_nhdsLT hu, hsub, isPreconnected_Ioo⟩

/-- **Closing lemma.** A bounded continuous function on `(lo, hi)` whose graph lies on the zero set of a
primitive bivariate polynomial has limits at both ends. -/
theorem tendsto_of_primitive_root {lo hi : ℝ} (h : lo < hi) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ioo lo hi)) (hb : ∃ B, ∀ t ∈ Ioo lo hi, |g t| ≤ B)
    (E : Polynomial (Polynomial ℝ)) (hE : E.IsPrimitive)
    (hroot : ∀ t ∈ Ioo lo hi, E.evalEval t (g t) = 0) :
    (∃ l, Tendsto g (𝓝[>] lo) (𝓝 l)) ∧ ∃ u, Tendsto g (𝓝[<] hi) (𝓝 u) := by
  obtain ⟨B, hB⟩ := hb
  exact ⟨exists_tendsto_of_root nhdsWithin_le_nhds (nhdsGT_preconnected_basis lo)
      (Ioo_mem_nhdsGT h) hg hB E (map_evalRingHom_ne_zero_of_isPrimitive hE lo) hroot,
    exists_tendsto_of_root nhdsWithin_le_nhds (nhdsLT_preconnected_basis hi)
      (Ioo_mem_nhdsLT h) hg hB E (map_evalRingHom_ne_zero_of_isPrimitive hE hi) hroot⟩

/-- **Closing lemma, last step.** A bounded continuous root branch of a primitive equation on `(lo,
hi)`
extends to a continuous function on `[lo, hi]` satisfying the equation on the closed interval. -/
theorem exists_closed_root_branch {lo hi : ℝ} (h : lo < hi) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ioo lo hi)) (hb : ∃ B, ∀ t ∈ Ioo lo hi, |g t| ≤ B)
    (E : Polynomial (Polynomial ℝ)) (hE : E.IsPrimitive)
    (hroot : ∀ t ∈ Ioo lo hi, E.evalEval t (g t) = 0) :
    ∃ gbar : ℝ → ℝ, ContinuousOn gbar (Icc lo hi) ∧ EqOn gbar g (Ioo lo hi) ∧
      ∀ t ∈ Icc lo hi, E.evalEval t (gbar t) = 0 := by
  obtain ⟨⟨la, hla⟩, ⟨lb, hlb⟩⟩ := tendsto_of_primitive_root h hg hb E hE hroot
  have hc : ContinuousOn (extendFrom (Ioo lo hi) g) (Icc lo hi) :=
    continuousOn_Icc_extendFrom_Ioo hg hla hlb
  have heq : EqOn (extendFrom (Ioo lo hi) g) g (Ioo lo hi) := extendFrom_extends hg
  refine ⟨extendFrom (Ioo lo hi) g, hc, heq, ?_⟩
  have hF : ContinuousOn (fun t => E.evalEval t (extendFrom (Ioo lo hi) g t)) (Icc lo hi) :=
    (contDiff_bivariateEvaluation E).continuous.comp_continuousOn (continuousOn_id.prodMk hc)
  have hzero : EqOn (fun t => E.evalEval t (extendFrom (Ioo lo hi) g t)) (fun _ => (0 : ℝ))
      (Icc lo hi) :=
    EqOn.of_subset_closure (fun t ht => by simp only [heq ht, hroot t ht]) hF continuousOn_const
      Ioo_subset_Icc_self (closure_Ioo h.ne).symm.subset
  exact fun t ht => hzero ht

/-- **Primitive parts.** The primitive part of a nonzero real bivariate polynomial is primitive,
nonzero,
of the same bidegree bounds, and has the same real roots over every parameter where the content
does not
vanish. The zeros of the content are zeros of the leading coefficient. -/
theorem primPart_bivariate (E : Polynomial (Polynomial ℝ)) (hE : E ≠ 0) :
    E.primPart.IsPrimitive ∧ E.primPart ≠ 0 ∧ E.primPart.natDegree = E.natDegree ∧
      (∀ D, (Bivariate.swap E).natDegree ≤ D → (Bivariate.swap E.primPart).natDegree ≤ D) ∧
      (∀ t, E.content.eval t = 0 → E.leadingCoeff.eval t = 0) ∧
      (∀ t y, E.primPart.evalEval t y = 0 → E.evalEval t y = 0) ∧
      ∀ t, E.content.eval t ≠ 0 → ∀ y, (E.evalEval t y = 0 ↔ E.primPart.evalEval t y = 0) := by
  have key : ∀ t y, E.evalEval t y = E.content.eval t * E.primPart.evalEval t y := by
    intro t y
    conv_lhs => rw [eq_C_content_mul_primPart E]
    rw [evalEval_mul, evalEval_C]
  refine ⟨isPrimitive_primPart E, primPart_ne_zero E, natDegree_primPart E, fun D hD => ?_,
    fun t h0 => ?_, fun t y h => by rw [key, h, mul_zero], fun t ht y => ?_⟩
  · exact (natDegree_bivariate_swap_le_iff _ D).2 (coeff_natDegree_le_of_dvd (primPart_dvd E) hE
      ((natDegree_bivariate_swap_le_iff E D).1 hD))
  · obtain ⟨q, hq⟩ := content_dvd_coeff (p := E) E.natDegree
    rw [leadingCoeff, hq, eval_mul, h0, zero_mul]
  · rw [key, mul_eq_zero, or_iff_right ht]

/-- The zeros of the content of a bivariate polynomial lie among the cuts of the cut lemma, so off the
cuts the real roots of `E(t, ·)` and of its primitive part agree. -/
theorem evalEval_primPart_iff_of_leadingCoeff {E : Polynomial (Polynomial ℝ)} (hE : E ≠ 0) {t : ℝ}
    (ht : E.leadingCoeff.eval t ≠ 0) (y : ℝ) :
    E.evalEval t y = 0 ↔ E.primPart.evalEval t y = 0 :=
  (primPart_bivariate E hE).2.2.2.2.2.2 t (fun h0 => ht ((primPart_bivariate E hE).2.2.2.2.1 t
    h0)) y

/-- **Cut and closing lemmas.** On every interval avoiding the cuts of the cut lemma, each bounded root
branch of `E` extends to a continuous function on the closed interval on which the primitive part of
`E` vanishes. -/
theorem exists_primitive_root_branches (E : Polynomial (Polynomial ℝ)) (hE : E ≠ 0) {D : ℕ}
    (hd : E.natDegree ≤ D ∧ (Bivariate.swap E).natDegree ≤ D) :
    ∃ cuts : Finset ℝ, cuts.card ≤ branchCutBound D ∧
      ∀ {lo hi : ℝ}, lo < hi → Disjoint (Ioo lo hi) (cuts : Set ℝ) →
        ∃ (n : ℕ) (r : ℝ → Fin n → ℝ), n ≤ D ∧ (∀ i, ContinuousOn (fun t => r t i) (Ioo lo hi)) ∧
          (∀ t ∈ Ioo lo hi, StrictMono (r t) ∧ ∀ y, E.evalEval t y = 0 ↔ ∃ i, r t i = y) ∧
          ∀ i, (∃ B, ∀ t ∈ Ioo lo hi, |r t i| ≤ B) →
            ∃ gbar : ℝ → ℝ, ContinuousOn gbar (Icc lo hi) ∧ EqOn gbar (fun t => r t i) (Ioo lo hi) ∧
              ∀ t ∈ Icc lo hi, E.primPart.evalEval t (gbar t) = 0 := by
  obtain ⟨cuts, hcard, hlc, hbr⟩ := exists_real_root_branches E hE hd
  refine ⟨cuts, hcard, fun {lo hi} hlohi hdisj => ?_⟩
  obtain ⟨n, r, hn, hc, hr⟩ := hbr hlohi hdisj
  refine ⟨n, r, hn, hc, hr, fun i hb => exists_closed_root_branch hlohi (hc i) hb _
    (isPrimitive_primPart E) fun t ht => ?_⟩
  have hlct : E.leadingCoeff.eval t ≠ 0 := hlc t fun h => Set.disjoint_left.1 hdisj ht h
  exact (evalEval_primPart_iff_of_leadingCoeff hE hlct _).1 ((hr t ht).2 _ |>.2 ⟨i, rfl⟩)

/-- **Cut and closing lemmas for a tuple of coordinate equations.** For nonzero `E₀, …, E_{k-1}` of
bidegree
at most `D`, there are at most `k * branchCutBound D` cuts such that on every interval avoiding
them the
real roots of each `Eᵢ(t, ·)` are continuous ordered branches, and every choice of one bounded
branch per
coordinate closes to a continuous curve on the closed interval whose coordinates satisfy the
primitive
parts of the `Eᵢ`. -/
theorem exists_root_branch_tuples {k D : ℕ} (E : Fin k → Polynomial (Polynomial ℝ))
    (hE : ∀ i, E i ≠ 0) (hd : ∀ i, (E i).natDegree ≤ D ∧ (Bivariate.swap (E i)).natDegree ≤ D) :
    ∃ cuts : Finset ℝ, cuts.card ≤ k * branchCutBound D ∧
      ∀ {lo hi : ℝ}, lo < hi → Disjoint (Ioo lo hi) (cuts : Set ℝ) →
        ∃ (n : Fin k → ℕ) (r : ∀ i, ℝ → Fin (n i) → ℝ), (∀ i, n i ≤ D) ∧
          (∀ i j, ContinuousOn (fun t => r i t j) (Ioo lo hi)) ∧
          (∀ i, ∀ t ∈ Ioo lo hi, StrictMono (r i t) ∧
            ∀ y, (E i).evalEval t y = 0 ↔ ∃ j, r i t j = y) ∧
          ∀ a : ∀ i, Fin (n i), (∀ i, ∃ B, ∀ t ∈ Ioo lo hi, |r i t (a i)| ≤ B) →
            ∃ gbar : Fin k → ℝ → ℝ, (∀ i, ContinuousOn (gbar i) (Icc lo hi)) ∧
              (∀ i, EqOn (gbar i) (fun t => r i t (a i)) (Ioo lo hi)) ∧
              ∀ i, ∀ t ∈ Icc lo hi, (E i).primPart.evalEval t (gbar i t) = 0 := by
  classical
  choose C hC hbr using fun i => exists_primitive_root_branches (E i) (hE i) (hd i)
  refine ⟨Finset.univ.biUnion C, ?_, fun {lo hi} hlohi hdisj => ?_⟩
  · refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ => hC i).trans ?_)
    simp
  have hdisj' : ∀ i, Disjoint (Ioo lo hi) (C i : Set ℝ) := fun i =>
    hdisj.mono_right (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem C (Finset.mem_univ i)))
  choose n r hn hc hr hcl using fun i => hbr i hlohi (hdisj' i)
  refine ⟨n, r, hn, hc, hr, fun a hb => ?_⟩
  choose gb h1 h2 h3 using fun i => hcl i (a i) (hb i)
  exact ⟨gb, h1, h2, h3⟩

end RealAlgebraicSets.RoadmapProof
