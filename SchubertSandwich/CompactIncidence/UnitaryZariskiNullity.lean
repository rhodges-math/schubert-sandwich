import SchubertSandwich.CompactIncidence.UnitaryAnalyticInterior
import SchubertSandwich.AnalyticNullSets.Complex
import SchubertSandwich.AnalyticNullSets.UnitaryPairDensity
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-! # Algebraic nullity in a compact unitary pair group

The interior of an analytic equality is clopen. At any interior point,
an open normal subgroup leaves a whole coset in the zero set. Its finite
index and the unitary pair's Zariski density make this coset Zariski dense.
Thus a proper algebraic locus has empty interior and its chart pullbacks
are null by analytic zero-set nullity.
-/

noncomputable section

namespace CompactIncidence

open Set Filter MeasureTheory MeasureTheory.Measure AnalyticNullSets
open scoped Topology BigOperators Matrix.Norms.Frobenius Classical

private theorem dense_ne_zero_of_entire {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hP : AnalyticOnNhd ℂ P univ) (hnonzero : ∃ M, P M ≠ 0) : Dense {M | P M ≠ 0} := by
  apply dense_iff_inter_open.mpr
  intro V hV hVne
  by_contra hempty
  obtain ⟨m, hm⟩ := hVne
  have hz : P =ᶠ[𝓝 m] 0 := by
    filter_upwards [hV.mem_nhds hm] with x hx
    by_contra hn
    exact hempty ⟨x, hx, hn⟩
  have h := hP.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ m) hz
  obtain ⟨M, hM⟩ := hnonzero
  exact hM (h (mem_univ M))

/-- Every right coset of an open normal subgroup of the unitary pair group
determines an entire function on the ambient complex matrix pair space. -/
theorem entire_zero_on_openNormalUnitaryCoset {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hP : AnalyticOnNhd ℂ P univ)
    (N : OpenNormalSubgroup (UnitaryPair n)) (G₀ : UnitaryPair n)
    (hzero : ∀ G ∈ N, P (unitaryPairMatrices (G * G₀)) = 0) : ∀ M, P M = 0 := by
  by_contra hnot
  obtain ⟨M₀, hM₀⟩ := not_forall.mp hnot
  let I := UnitaryPair n ⧸ N.toSubgroup
  have : Finite I := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  let : Fintype I := Fintype.ofFinite I
  let representative : I → UnitaryPair n := Quotient.out
  let F := fun i M => P (unitaryRightMatrixMul ((representative i)⁻¹ * G₀) M)
  have hF (i : I) : AnalyticOnNhd ℂ (F i) univ := by
    intro M _
    exact (hP _ (mem_univ _)).comp ((unitaryRightMatrixMul _).analyticAt M)
  have hFnonzero (i : I) : ∃ M, F i M ≠ 0 := by
    let G := (representative i)⁻¹ * G₀
    refine ⟨unitaryRightMatrixMul G⁻¹ M₀, ?_⟩
    change P (unitaryRightMatrixMul G (unitaryRightMatrixMul G⁻¹ M₀)) ≠ 0
    rwa [unitaryRightMatrixMul_inv]
  have hD (i : I) : Dense {M | F i M ≠ 0} := dense_ne_zero_of_entire (hF i) (hFnonzero i)
  have hO (i : I) : IsOpen {M | F i M ≠ 0} :=
    isOpen_ne_fun (continuousOn_univ.mp (hF i).continuousOn) continuous_const
  have hDense (s : Finset I) : Dense (⋂ i ∈ (s : Set I), {M | F i M ≠ 0}) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s _ ih =>
      rw [Finset.coe_insert, biInter_insert]
      exact (hD i).inter_of_isOpen_left ih (hO i)
  have hDall : Dense (⋂ i : I, {M | F i M ≠ 0}) := by
    simpa only [Finset.coe_univ, mem_univ, iInter_true] using hDense Finset.univ
  obtain ⟨M, hM⟩ := hDall.nonempty
  let Q := fun M => ∏ i : I, F i M
  have hQ : AnalyticOnNhd ℂ Q univ := Finset.analyticOnNhd_fun_prod _ fun i _ => hF i
  have hQzero (G : UnitaryPair n) : Q (unitaryPairMatrices G) = 0 := by
    let i : I := QuotientGroup.mk G
    have hi : QuotientGroup.mk (representative i) = i := Quotient.out_eq' i
    have hi' : (G : UnitaryPair n ⧸ N.toSubgroup) =
        (representative i : UnitaryPair n ⧸ N.toSubgroup) := hi.symm
    have hmem := QuotientGroup.eq_iff_div_mem.mp hi'
    rw [div_eq_mul_inv] at hmem
    have hz := hzero _ hmem
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    change P (unitaryRightMatrixMul ((representative i)⁻¹ * G₀)
      (unitaryPairMatrices G)) = 0
    simpa only [unitaryRightMatrixMul_unitary, ← mul_assoc] using hz
  have hQall := entire_zero_on_unitary_pair hQ
    (fun A hA B hB => hQzero (⟨A, hA⟩, ⟨B, hB⟩))
  have hne : Q M ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => mem_iInter.mp hM i)
  exact hne (hQall M.1 M.2)

/-- A nonzero entire function has no open zero set in the unitary pair group. -/
theorem interior_unitaryZeroSet_eq_empty {n : ℕ} (hn : 0 < n)
    {P : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hP : AnalyticOnNhd ℂ P univ) (hnonzero : ∃ M, P M ≠ 0) :
    interior {G : UnitaryPair n | P (unitaryPairMatrices G) = 0} = ∅ := by
  let Z : Set (UnitaryPair n) := {G | P (unitaryPairMatrices G) = 0}
  let U := interior Z
  have hclopen : IsClopen U := isClopen_interior_unitaryZeroSet hn hP
  apply eq_empty_iff_forall_notMem.mpr
  intro G₀ hG₀
  let V : Set (UnitaryPair n) := (fun G => G * G₀) ⁻¹' U
  have hV : IsClopen V := ⟨hclopen.1.preimage (continuous_id.mul_const _),
    hclopen.2.preimage (continuous_id.mul_const _)⟩
  have hOne : (1 : UnitaryPair n) ∈ V := by simpa only [V, mem_preimage, one_mul] using hG₀
  obtain ⟨N, hN⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one hV hOne
  have hc : ∀ G ∈ N, P (unitaryPairMatrices (G * G₀)) = 0 := by
    intro G hG
    have h : G * G₀ ∈ Z := interior_subset (show G * G₀ ∈ U from hN hG)
    exact h
  obtain ⟨M, hM⟩ := hnonzero
  exact hM (entire_zero_on_openNormalUnitaryCoset hP N G₀ hc M)

/-- A proper analytic zero set in the unitary pair group is null for invariant measure. -/
theorem measure_unitaryPair_entire_zero {n : ℕ} (hn : 0 < n)
    (μ : Measure (UnitaryPair n)) [SFinite μ] [IsMulLeftInvariant μ]
    {P : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hP : AnalyticOnNhd ℂ P univ) (hnonzero : ∃ M, P M ≠ 0) :
    μ {G : UnitaryPair n | P (unitaryPairMatrices G) = 0} = 0 := by
  let Z : Set (UnitaryPair n) := {G | P (unitaryPairMatrices G) = 0}
  have hcont := (continuousOn_univ.mp hP.continuousOn).comp continuous_unitaryPairMatrices
  apply measure_zero_of_positiveUnitaryChart_ae hn μ
    (isClosed_eq hcont continuous_const).measurableSet
  intro G
  let Q := fun y => P (unitaryRightMatrixMul G (positiveTargetChart y))
  have hQne : ∃ y ∈ targetBox n, Q y ≠ 0 := by
    by_contra hnot
    have hsubset : range (fun y => positiveUnitaryChart hn y * G) ⊆ Z := by
      rintro _ ⟨y, rfl⟩
      by_contra hy
      exact hnot ⟨y.val, y.property, hy⟩
    have hinterior := interior_maximal hsubset (isOpen_range_positiveUnitaryChart_mul hn G)
    have hG : G ∈ range (fun y => positiveUnitaryChart hn y * G) :=
      ⟨⟨0, zero_mem_targetBox n⟩, by simp only [positiveUnitaryChart_zero, one_mul]⟩
    have hc := hinterior hG
    have hempty : interior Z = ∅ := interior_unitaryZeroSet_eq_empty hn hP hnonzero
    rw [hempty] at hc
    exact hc
  have hzero := volume_complex_zeroSet (analyticOnNhd_unitarySection_translate hn hP G)
    (isOpen_targetBox n) (isPreconnected_targetBox n) hQne
  have hvol : ∀ᵐ y ∂volume.restrict (targetBox n), Q y ≠ 0 := by
    rw [ae_restrict_iff' (isOpen_targetBox n).measurableSet, ae_iff]
    simpa only [not_imp, not_not] using hzero
  exact (ae_restrict_iff_subtype (isOpen_targetBox n).measurableSet).mp hvol

end CompactIncidence
