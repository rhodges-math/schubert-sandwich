import SchubertSandwich.RealAlgebraicSets.RoadmapProof.CurveFArcs
import SchubertSandwich.RealAlgebraicSets.RoadmapProof.CurveAComponent
import SchubertSandwich.RealAlgebraicSets.RoadmapProof.CurveBClosing
import SchubertSandwich.RealAlgebraicSets.RoadmapProof.CurveC3Rigidity
import SchubertSandwich.RealAlgebraicSets.RoadmapProof.CurveGBand

/-! # Distinguished curves in dimensions at least two

Exceptional heights are the union of band heights, branch cuts, rigidity zeros and two outer
endpoints. Between consecutive heights, the ordered root tuples whose images lie in the zero set
extend to closed arcs. These arcs meet every connected component of every fiber at a
nonexceptional height.
-/

namespace RealAlgebraicSets.RoadmapProof

open Set Polynomial

/-- **Curve segments in `ℝ^(k+2)`** (CS1 and Proposition 15.4) with explicit bounds. -/
theorem curveSegments_succ (k d : ℕ) (p : MvPolynomial (Fin (k + 2)) ℝ) (hp : p.totalDegree ≤ d)
    (hV : Bornology.IsBounded (algebraicZeroSet p)) :
    ∃ (H : Finset ℝ) (m : ℕ) (curves : Fin m → CoordinateArc (k + 2) (curveEqnBound k d)),
      H.card ≤ curveHeightBound k d ∧ m ≤ curveCountBound k d ∧
      (∀ j, (curves j).lo < (curves j).hi) ∧
      (∀ j, Disjoint (Ioo (curves j).lo (curves j).hi) (H : Set ℝ)) ∧
      (∀ j, ∀ t ∈ Icc (curves j).lo (curves j).hi, (curves j).path t 0 = t) ∧
      (∀ j, (curves j).image ⊆ algebraicZeroSet p) ∧
      (∀ s, s ∉ H → ∀ x ∈ firstFiber (algebraicZeroSet p) s, ∃ j,
        s ∈ Icc (curves j).lo (curves j).hi ∧
        (curves j).path s ∈ connectedComponentIn (firstFiber (algebraicZeroSet p) s) x) ∧
      CurveBandProperty (algebraicZeroSet p) H := by
  classical
  set V := algebraicZeroSet p with hVdef
  set D := curveEqnBound k d with hDdef
  -- a bound for the coordinates of `V`
  obtain ⟨R, hR⟩ := (isBounded_iff_forall_norm_le).1 hV
  have hV' : ∀ x : Fin (k + 2) → ℝ, MvPolynomial.eval x p = 0 → ∀ i, |x i| ≤ R := by
    intro x hx i
    have hmem : WithLp.toLp 2 x ∈ V := hx
    have h1 := PiLp.norm_apply_le (WithLp.toLp 2 x) i
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (hR _ hmem)
  -- Part A, and the shifted equations
  obtain ⟨E, hEbd, hA⟩ := exists_polar_limit_with_equations p hV'
  have hpol := polar_bounds k d p hp
  let E' : Fin (k + 1) → Polynomial (Polynomial ℝ) := fun i => E i * X
  have hE' : ∀ i, _ := fun i => mulX_props (E i) (hEbd i).1
  have hE'ne : ∀ i, E' i ≠ 0 := fun i => (hE' i).1
  have hE'pos : ∀ i, 0 < (E' i).natDegree := fun i => by
    rw [(hE' i).2.1]
    omega
  have hE'd : ∀ i, (E' i).natDegree ≤ D ∧ (Bivariate.swap (E' i)).natDegree ≤ D := fun i =>
    ⟨by rw [(hE' i).2.1]; exact curveEqnBound_ge_left k d _ ((hEbd i).2.1.trans hpol.1),
      (hE' i).2.2.1 D (curveEqnBound_ge_right k d _ ((hEbd i).2.2.trans hpol.2))⟩
  -- the band heights, the branch cuts and the rigidity zeros
  obtain ⟨Hb, hHb, hband⟩ := exists_bandProperty (k + 1) d p hp hV
  obtain ⟨cuts, hcuts, hbr⟩ := exists_root_branch_tuples E' hE'ne hE'd
  obtain ⟨Z, hZ, hrig⟩ := exists_membership_rigidity_zeroSet p E' hE'pos hE'd hp
  set H : Finset ℝ := Hb ∪ cuts ∪ Z ∪ {-(R + 1), R + 1} with hHdef
  have hHcard : H.card ≤ curveHeightBound k d := by
    have h1 := Finset.card_union_le (Hb ∪ cuts ∪ Z) {-(R + 1), R + 1}
    have h2 := Finset.card_union_le (Hb ∪ cuts) Z
    have h3 := Finset.card_union_le Hb cuts
    have h4 : ({-(R + 1), R + 1} : Finset ℝ).card ≤ 2 := Finset.card_le_two
    rw [hHdef]
    unfold curveHeightBound
    rw [← hDdef]
    omega
  have hHbH : Hb ⊆ H := fun x hx => by simp [hHdef, hx]
  have hcutsH : cuts ⊆ H := fun x hx => by simp [hHdef, hx]
  have hZH : Z ⊆ H := fun x hx => by simp [hHdef, hx]
  -- the gaps of `H`
  set G : Finset (ℝ × ℝ) :=
    (H ×ˢ H).filter (fun g => g.1 < g.2 ∧ ∀ h ∈ H, ¬ (g.1 < h ∧ h < g.2)) with hGdef
  have hlt : ∀ g : G, g.1.1 < g.1.2 := fun g => (Finset.mem_filter.1 g.2).2.1
  have hdisjH : ∀ g : G, Disjoint (Ioo g.1.1 g.1.2) (H : Set ℝ) := fun g =>
    Set.disjoint_left.2 fun t ht htH => (Finset.mem_filter.1 g.2).2.2 t htH ht
  have hdisjC : ∀ g : G, Disjoint (Ioo g.1.1 g.1.2) (cuts : Set ℝ) := fun g =>
    (hdisjH g).mono_right (Finset.coe_subset.2 hcutsH)
  have hdisjZ : ∀ g : G, Disjoint (Ioo g.1.1 g.1.2) (Z : Set ℝ) := fun g =>
    (hdisjH g).mono_right (Finset.coe_subset.2 hZH)
  choose n rr hn hc hr hcl using fun g : G => hbr (hlt g) (hdisjC g)
  -- the kept branch tuples and their closed extensions
  let kept : ∀ g : G, (∀ i, Fin (n g i)) → Prop := fun g a =>
    ∀ t ∈ Ioo g.1.1 g.1.2, WithLp.toLp 2 (Fin.cons t (fun i => rr g i t (a i)) : Fin (k + 2) → ℝ)
      ∈ V
  have hbd : ∀ g a, kept g a → ∀ i, ∃ B, ∀ t ∈ Ioo g.1.1 g.1.2, |rr g i t (a i)| ≤ B :=
    fun g a h i => ⟨R, fun t ht => by
      have := hV' (Fin.cons t (fun i => rr g i t (a i))) (h t ht) i.succ
      simpa only [Fin.cons_succ] using this⟩
  choose gbar hgc hgeq hgroot using
    fun (g : G) (a : ∀ i, Fin (n g i)) (h : kept g a) => hcl g a (hbd g a h)
  have hP : ∀ i, (E' i).primPart ≠ 0 := fun i => (primPart_bivariate _ (hE'ne i)).2.1
  have hPd : ∀ i, (E' i).primPart.natDegree ≤ D ∧ (Bivariate.swap (E' i).primPart).natDegree ≤ D :=
    fun i => ⟨(primPart_bivariate _ (hE'ne i)).2.2.1.le.trans (hE'd i).1,
      (primPart_bivariate _ (hE'ne i)).2.2.2.1 D (hE'd i).2⟩
  let ι := Σ g : G, {a : ∀ i, Fin (n g i) // kept g a}
  let arc : ι → CoordinateArc (k + 2) D := fun q =>
    branchArc (hlt q.1).le (gbar q.1 q.2.1 q.2.2) (hgc q.1 q.2.1 q.2.2) (fun i => (E' i).primPart)
      hP hPd (one_le_curveEqnBound k d) (hgroot q.1 q.2.1 q.2.2)
  have himage : ∀ q : ι, (arc q).image ⊆ V := by
    rintro ⟨g, a, h⟩
    refine (image_subset_of_Ioo (hlt g) (arc ⟨g, a, h⟩).continuousOn (isClosed_algebraicZeroSet' p)
      (fun t ht => ?_) : (arc ⟨g, a, h⟩).path '' Icc g.1.1 g.1.2 ⊆ V)
    have heq : (fun i => gbar g a h i t) = fun i => rr g i t (a i) :=
      funext fun i => hgeq g a h i ht
    change WithLp.toLp 2 (Fin.cons t (fun i => gbar g a h i t) : Fin (k + 2) → ℝ) ∈ V
    rw [heq]
    exact h t ht
  -- the count of the curves
  have hm : Fintype.card ι ≤ curveCountBound k d := by
    calc Fintype.card ι = ∑ g : G, Fintype.card {a : ∀ i, Fin (n g i) // kept g a} :=
          Fintype.card_sigma
      _ ≤ ∑ _g : G, D ^ (k + 1) := Finset.sum_le_sum fun g _ => by
          refine (Fintype.card_subtype_le _).trans ?_
          rw [Fintype.card_pi]
          simp only [Fintype.card_fin]
          exact (Finset.prod_le_pow_card _ _ _ fun i _ => hn g i).trans (by simp)
      _ = G.card * D ^ (k + 1) := by simp
      _ ≤ H.card * H.card * D ^ (k + 1) := Nat.mul_le_mul_right _
          ((Finset.card_filter_le _ _).trans (Finset.card_product _ _).le)
      _ ≤ curveCountBound k d := by
          unfold curveCountBound
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hHcard hHcard)
  refine ⟨H, Fintype.card ι, fun j => arc ((Fintype.equivFin ι).symm j), hHcard, hm,
    fun j => hlt _, fun j => hdisjH _, fun j t _ => branchArc_path_zero _ _ _ _ _ _ _ _ t,
    fun j => himage _, ?_, hband.mono hHbH⟩
  -- CS1
  intro s hs x hx
  obtain ⟨hxV, hx0⟩ := hx
  set y0 : Fin (k + 1) → ℝ := Fin.tail x.ofLp with hy0
  have hxeq : x.ofLp = Fin.cons s y0 := by
    rw [← hx0]
    exact (Fin.cons_self_tail x.ofLp).symm
  have hxp : MvPolynomial.eval (Fin.cons s y0 : Fin (k + 2) → ℝ) p = 0 := by
    have h : MvPolynomial.eval x.ofLp p = 0 := hxV
    rwa [hxeq] at h
  have hsR : |s| ≤ R := by simpa using hV' _ hxp 0
  obtain ⟨y, hycc, hyE⟩ := hA s y0 hxp
  have hyV : MvPolynomial.eval (Fin.cons s y : Fin (k + 2) → ℝ) p = 0 := by
    have h := connectedComponentIn_subset _ _ hycc
    exact h
  -- the gap containing `s`
  have hR1 : -(R + 1) < s ∧ s < R + 1 := by
    constructor <;> linarith [(abs_le.1 hsR).1, (abs_le.1 hsR).2]
  have hlo_ne : (H.filter (· < s)).Nonempty :=
    ⟨-(R + 1), Finset.mem_filter.2 ⟨by simp [hHdef], hR1.1⟩⟩
  have hhi_ne : (H.filter (s < ·)).Nonempty :=
    ⟨R + 1, Finset.mem_filter.2 ⟨by simp [hHdef], hR1.2⟩⟩
  set lo := (H.filter (· < s)).max' hlo_ne with hlodef
  set hi := (H.filter (s < ·)).min' hhi_ne with hhidef
  have hlo := Finset.mem_filter.1 (Finset.max'_mem _ hlo_ne)
  have hhi := Finset.mem_filter.1 (Finset.min'_mem _ hhi_ne)
  rw [← hlodef] at hlo
  rw [← hhidef] at hhi
  have hgap : ∀ h ∈ H, ¬ (lo < h ∧ h < hi) := by
    rintro h hH ⟨h1, h2⟩
    rcases lt_trichotomy h s with h3 | h3 | h3
    · exact absurd (Finset.le_max' _ h (Finset.mem_filter.2 ⟨hH, h3⟩)) (not_le.2 h1)
    · exact hs (h3 ▸ hH)
    · exact absurd (Finset.min'_le _ h (Finset.mem_filter.2 ⟨hH, h3⟩)) (not_le.2 h2)
  have hgG : (lo, hi) ∈ G :=
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hlo.1, hhi.1⟩, hlo.2.trans hhi.2, hgap⟩
  let g : G := ⟨(lo, hi), hgG⟩
  have hsg : s ∈ Ioo g.1.1 g.1.2 := ⟨hlo.2, hhi.2⟩
  -- the branch tuple through `y`
  have hya : ∀ i, ∃ j, rr g i s j = y i := fun i =>
    ((hr g i s hsg).2 (y i)).1 ((hE' i).2.2.2 s (y i) (hyE i))
  choose a ha using hya
  have hcont : ContinuousOn (fun t => fun i => rr g i t (a i)) (Ioo g.1.1 g.1.2) :=
    continuousOn_pi.2 fun i => hc g i (a i)
  have hroots : ∀ t ∈ Ioo g.1.1 g.1.2, ∀ i, (E' i).evalEval t (rr g i t (a i)) = 0 :=
    fun t ht i => ((hr g i t ht).2 _).2 ⟨a i, rfl⟩
  have hys : (fun i => rr g i s (a i)) = y := funext ha
  have hkept : kept g a := by
    rcases hrig isPreconnected_Ioo (hdisjZ g) _ hcont hroots with hin | hout
    · exact hin
    · exfalso
      refine hout s hsg ?_
      change MvPolynomial.eval (Fin.cons s (fun i => rr g i s (a i)) : Fin (k + 2) → ℝ) p = 0
      rw [hys]
      exact hyV
  let q : ι := ⟨g, ⟨a, hkept⟩⟩
  refine ⟨Fintype.equivFin ι q, ?_, ?_⟩
  · simp only [Equiv.symm_apply_apply]
    exact Ioo_subset_Icc_self hsg
  · simp only [Equiv.symm_apply_apply]
    change WithLp.toLp 2 (Fin.cons s (fun i => gbar g a hkept i s) : Fin (k + 2) → ℝ) ∈
      connectedComponentIn (firstFiber V s) x
    have hgs : (fun i => gbar g a hkept i s) = y :=
      funext fun i => (hgeq g a hkept i hsg).trans (ha i)
    rw [hgs]
    let φ : (Fin (k + 1) → ℝ) → EuclideanSpace ℝ (Fin (k + 2)) :=
      fun z => WithLp.toLp 2 (Fin.cons s z : Fin (k + 2) → ℝ)
    have hφ : Continuous φ :=
      (PiLp.continuous_toLp 2 _).comp (continuous_const.finCons continuous_id)
    have hsub : φ '' connectedComponentIn
        {z : Fin (k + 1) → ℝ | MvPolynomial.eval (Fin.cons s z : Fin (k + 2) → ℝ) p = 0} y0 ⊆
        firstFiber V s := by
      rintro _ ⟨z, hz, rfl⟩
      have hz' := connectedComponentIn_subset _ _ hz
      refine ⟨hz', ?_⟩
      change (Fin.cons s z : Fin (k + 2) → ℝ) 0 = s
      exact Fin.cons_zero _ _
    have hx' : φ y0 = x := by
      change WithLp.toLp 2 (Fin.cons s y0 : Fin (k + 2) → ℝ) = x
      rw [← hxeq]
    have hcc := (isPreconnected_connectedComponentIn.image φ
      hφ.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem φ (mem_connectedComponentIn hxp)) hsub
    rw [hx'] at hcc
    exact hcc (mem_image_of_mem φ hycc)

end RealAlgebraicSets.RoadmapProof
