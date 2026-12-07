import SchubertSandwich.RealAlgebraicSets.Roadmaps.RegularBandRetraction
import SchubertSandwich.RealAlgebraicSets.Roadmaps.SetLimits
import Mathlib.Analysis.Real.Hyperreal

/-! # Connected components of sublevels with a regular upper band -/
namespace RealAlgebraicSets

open Set Filter
open scoped Topology

variable {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I] [Fintype J]

/-- A regular band at the top of a compact sublevel retracts to its
bottom level, leaving all points below it fixed. -/
theorem exists_regularSublevelRetraction {p : I → E → ℝ} {q : J → E → ℝ} {G : E → ℝ}
    (hp : ∀ i, ContDiff ℝ 2 (p i)) (hq : ∀ j, ContDiff ℝ 2 (q j)) (hG : ContDiff ℝ 2 G)
    {l b : ℝ} (hlb : l ≤ b) (hS : IsCompact (basicClosedSet p q))
    (hreg : ∀ x ∈ basicClosedSet p q ∩ G ⁻¹' Icc l b, RegularActiveLevel p q G x) :
    let U := basicClosedSet p q ∩ G ⁻¹' Iic b
    let L := basicClosedSet p q ∩ G ⁻¹' Iic l
    ∃ r : E → E, ContinuousOn r U ∧ MapsTo r U L ∧ EqOn r id L ∧
      ∀ x ∈ U, JoinedIn U x (r x) := by
  let S := basicClosedSet p q
  let U := S ∩ G ⁻¹' Iic b
  let L := S ∩ G ⁻¹' Iic l
  let B := S ∩ G ⁻¹' Icc l b
  have hL : IsClosed L := hS.isClosed.inter (isClosed_Iic.preimage hG.continuous)
  have hB : IsClosed B := hS.isClosed.inter (isClosed_Icc.preimage hG.continuous)
  have hKB : IsCompact B := hS.inter_right (isClosed_Icc.preimage hG.continuous)
  have hLU : L ⊆ U := fun _ h => ⟨h.1, h.2.trans hlb⟩
  have hBU : B ⊆ U := fun _ h => ⟨h.1, h.2.2⟩
  have hULB : U = L ∪ B := by
    apply subset_antisymm _ (union_subset hLU hBU)
    intro x hx
    by_cases hl : G x ≤ l
    · exact Or.inl ⟨hx.1, hl⟩
    · exact Or.inr ⟨hx.1, (le_of_lt (lt_of_not_ge hl)), hx.2⟩
  obtain ⟨rB, hrB, hmap, hid, hpath⟩ :=
    exists_regularBandRetraction hp hq hG (show l ∈ Icc l b from ⟨le_rfl, hlb⟩) hKB hreg
  let r (x : E) := if G x ≤ l then x else rB x
  have hrL : EqOn r id L := fun _ hx => ite_eq_left hx.2
  have hrB' : EqOn r rB B := by
    intro x hx
    by_cases hl : G x ≤ l
    · have heq : G x = l := le_antisymm hl hx.2.1
      exact (ite_eq_left hl).trans (hid ⟨hx, heq⟩).symm
    · exact ite_eq_right hl
  refine ⟨r, ?_, ?_, hrL, ?_⟩
  · change ContinuousOn r U
    rw [hULB]
    exact (continuousOn_id.congr hrL).union_of_isClosed (hrB.congr hrB') hL hB
  · intro x hx
    rcases (hULB ▸ (show x ∈ U from hx) : x ∈ L ∪ B) with hx | hx
    · rwa [hrL hx]
    · have hy : G (rB x) = l := (hmap hx).2
      rw [hrB' hx]
      exact ⟨(hmap hx).1.1, hy.le⟩
  · intro x hx
    rcases (hULB ▸ (show x ∈ U from hx) : x ∈ L ∪ B) with hx | hx
    · rw [hrL hx]
      exact JoinedIn.refl (hLU hx)
    · rw [hrB' hx]
      exact (hpath x hx).mono hBU

private theorem component_sublevel_of_regular_band {p : I → E → ℝ} {q : J → E → ℝ}
    {G : E → ℝ} (hp : ∀ i, ContDiff ℝ 2 (p i)) (hq : ∀ j, ContDiff ℝ 2 (q j))
    (hG : ContDiff ℝ 2 G) {l b : ℝ} (hlb : l ≤ b) (hS : IsCompact (basicClosedSet p q))
    (hreg : ∀ x ∈ basicClosedSet p q ∩ G ⁻¹' Icc l b, RegularActiveLevel p q G x)
    {x : E} (hx : x ∈ basicClosedSet p q ∩ G ⁻¹' Iic b) :
    IsConnected
      (connectedComponentIn (basicClosedSet p q ∩ G ⁻¹' Iic b) x ∩ G ⁻¹' Iic l) := by
  let U := basicClosedSet p q ∩ G ⁻¹' Iic b
  let L := basicClosedSet p q ∩ G ⁻¹' Iic l
  let C := connectedComponentIn U x
  have hCU : C ⊆ U := connectedComponentIn_subset _ _
  obtain ⟨r, hr, hmap, hid, hpath⟩ := exists_regularSublevelRetraction hp hq hG hlb hS hreg
  have himage : r '' C = C ∩ G ⁻¹' Iic l := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨γ, hγ⟩ := hpath y (hCU hy)
      have hyγ : y ∈ range γ := ⟨0, γ.source⟩
      have hrγ : r y ∈ range γ := ⟨1, γ.target⟩
      have hγU : range γ ⊆ U := fun _ ⟨t, ht⟩ => ht ▸ hγ t
      have hrC := (isPreconnected_range γ.continuous).subset_connectedComponentIn hyγ hγU hrγ
      rw [← connectedComponentIn_eq hy] at hrC
      exact ⟨hrC, (hmap (hCU hy)).2⟩
    · intro hz
      exact ⟨z, hz.1, hid ⟨(hCU hz.1).1, hz.2⟩⟩
  rw [← himage]
  exact (isConnected_connectedComponentIn_iff.mpr hx).image _ (hr.mono hCU)

/-- If the interval above a level has no critical values, the component's
closed sublevel at that level is connected. Clip at regular levels and take
the compact limit as those levels descend. -/
theorem component_sublevel_of_no_critical_values {p : I → E → ℝ} {q : J → E → ℝ}
    {G : E → ℝ} (hp : ∀ i, ContDiff ℝ 2 (p i)) (hq : ∀ j, ContDiff ℝ 2 (q j))
    (hG : ContDiff ℝ 2 G) {a b : ℝ} (hab : a < b) (hS : IsCompact (basicClosedSet p q))
    (hreg : ∀ x ∈ basicClosedSet p q ∩ G ⁻¹' Ioc a b, RegularActiveLevel p q G x)
    {x : E} (hx : x ∈ basicClosedSet p q ∩ G ⁻¹' Iic b) :
    IsConnected
      (connectedComponentIn (basicClosedSet p q ∩ G ⁻¹' Iic b) x ∩ G ⁻¹' Iic a) := by
  let U := basicClosedSet p q ∩ G ⁻¹' Iic b
  let C := connectedComponentIn U x
  have hU : IsCompact U := hS.inter_right (isClosed_Iic.preimage hG.continuous)
  have hCU : C ⊆ U := connectedComponentIn_subset _ _
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hC : IsClosed C := by
    apply isClosed_of_closure_subset
    exact (isPreconnected_connectedComponentIn (x := x)
      (F := U)).closure.subset_connectedComponentIn
      (subset_closure hxC) (closure_minimal hCU hU.isClosed)
  have hKC : IsCompact C := hU.of_isClosed_subset hC hCU
  let l (n : ℕ) := a + (b - a) / ((n : ℝ) + 1)
  let A (n : ℕ) := C ∩ G ⁻¹' Iic (l n)
  have hl (n : ℕ) : l n ∈ Ioc a b := by
    dsimp [l]
    have hden : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hden' : 0 < (n : ℝ) + 1 := zero_lt_one.trans_le hden
    have hδ : 0 < (b - a) / ((n : ℝ) + 1) := div_pos (sub_pos.mpr hab) hden'
    have hu : (b - a) / ((n : ℝ) + 1) ≤ b - a :=
      div_le_self (sub_nonneg.mpr hab.le) hden
    exact ⟨by linarith, by linarith⟩
  have ht : Tendsto l atTop (𝓝 a) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b - a)
    simpa only [l, mul_one_div, mul_zero, add_zero] using
      ((tendsto_const_nhds (x := a)).add h)
  have hc (n : ℕ) : IsConnected (A n) :=
    component_sublevel_of_regular_band hp hq hG (hl n).2 hS
      (fun y hy => hreg y ⟨hy.1, (hl n).1.trans_le hy.2.1, hy.2.2⟩) hx
  obtain ⟨_, hconn⟩ := isCompact_isConnected_familyClusterSet
    (l := hyperfilter ℕ) hKC (.of_forall (fun _ => inter_subset_left)) (.of_forall hc)
  have heq : familyClusterSet (hyperfilter ℕ) A = C ∩ G ⁻¹' Iic a := by
    apply subset_antisymm
    · intro y hy
      refine ⟨familyClusterSet_subset_of_eventually hC (.of_forall (fun _ => inter_subset_left)) hy,
        ?_⟩
      change G y ≤ a
      by_contra! h
      let r := (a + G y) / 2
      have har : a < r := by dsimp [r]; linarith
      have hry : r < G y := by dsimp [r]; linarith
      have hf : ∀ᶠ n in hyperfilter ℕ, l n < r :=
        Nat.hyperfilter_le_atTop ((tendsto_order.mp ht).2 r har)
      have hz := familyClusterSet_subset_of_eventually (isClosed_Iic.preimage hG.continuous)
        (hf.mono fun _ hn _ hz => (hz.2).trans hn.le) hy
      exact (not_le_of_gt hry) hz
    · intro y hy
      apply mem_iInter.mpr
      intro D
      have hD : ∀ᶠ n in hyperfilter ℕ, n ∈ D.val := D.property
      obtain ⟨n, hn⟩ := hD.exists
      exact subset_closure (mem_iUnion.mpr ⟨⟨n, hn⟩, hy.1, hy.2.trans (hl n).1.le⟩)
  rwa [heq] at hconn

end RealAlgebraicSets
