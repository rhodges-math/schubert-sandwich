import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Separation.Regular

/-! # Compact connected limits of bounded families

Taking a cluster set along an ultrafilter preserves connectedness for
families eventually contained in a common compact set. This gives the
topological limit step for real perturbations.
-/

namespace RealAlgebraicSets

open Filter Set
open scoped Topology

variable {ι X : Type*} [TopologicalSpace X]

/-- The points lying in the closure of the union over each large index set. -/
def familyClusterSet (l : Filter ι) (S : ι → Set X) : Set X :=
  ⋂ A : {A : Set ι // A ∈ l}, closure (⋃ i : A.val, S i.val)

/-- The cluster set of a family is closed. -/
theorem isClosed_familyClusterSet (l : Filter ι) (S : ι → Set X) :
    IsClosed (familyClusterSet l S) :=
  isClosed_iInter fun _ => isClosed_closure

/-- An eventual closed bound on the sets also bounds their cluster set. -/
theorem familyClusterSet_subset_of_eventually {l : Filter ι} {S : ι → Set X}
    {B : Set X} (hB : IsClosed B) (h : ∀ᶠ i in l, S i ⊆ B) :
    familyClusterSet l S ⊆ B := by
  intro x hx
  apply closure_minimal _ hB (mem_iInter.mp hx ⟨{i | S i ⊆ B}, h⟩)
  intro y hy
  obtain ⟨i, hiy⟩ := mem_iUnion.mp hy
  exact i.property hiy

/-- A cluster point of an eventual selection belongs to the family's
cluster set. -/
theorem mem_familyClusterSet_of_mapClusterPt {l : Filter ι} {S : ι → Set X}
    {v : ι → X} {x : X} (hv : ∀ᶠ i in l, v i ∈ S i) (hx : MapClusterPt x l v) :
    x ∈ familyClusterSet l S := by
  change ClusterPt x (Filter.map v l) at hx
  apply mem_iInter.mpr
  intro A
  apply hx.mem_closure_of_mem
  change ∀ᶠ i in l, v i ∈ ⋃ j : A.val, S j.val
  filter_upwards [A.property, hv] with i hi hvi
  exact mem_iUnion.mpr ⟨⟨i, hi⟩, hvi⟩

private theorem frequently_inter_of_mem_familyClusterSet {l : Filter ι} {S : ι → Set X}
    {U : Set X} {x : X} (hU : IsOpen U) (hx : x ∈ familyClusterSet l S) (hxU : x ∈ U) :
    ∃ᶠ i in l, (S i ∩ U).Nonempty := by
  by_contra h
  have havoid : ∀ᶠ i in l, ¬(S i ∩ U).Nonempty := by
    simpa only [Filter.Frequently, not_not] using h
  have hsub : ∀ᶠ i in l, S i ⊆ Uᶜ :=
    havoid.mono fun i hi y hy hyU => hi ⟨y, hy, hyU⟩
  exact familyClusterSet_subset_of_eventually hU.isClosed_compl hsub hx hxU

omit [TopologicalSpace X] in
private theorem exists_eventual_selection {l : Filter ι} [l.NeBot]
    {P : ι → X → Prop} (h : ∀ᶠ i in l, ∃ x, P i x) : ∃ v : ι → X, ∀ᶠ i in l, P i (v i) := by
  classical
  obtain ⟨_, x, _⟩ := h.exists
  refine ⟨fun i => if hi : ∃ y, P i y then hi.choose else x, ?_⟩
  filter_upwards [h] with i hi
  simpa only [dite_eq_left hi] using hi.choose_spec

private theorem eventually_subset_of_cluster_subset {l : Ultrafilter ι} {S : ι → Set X}
    {B U : Set X} (hB : IsCompact B) (hbound : ∀ᶠ i in l, S i ⊆ B)
    (hU : IsOpen U) (hle : familyClusterSet l S ⊆ U) :
    ∀ᶠ i in l, S i ⊆ U := by
  by_contra h
  have hfreq : ∃ᶠ i in l, ¬S i ⊆ U := by
    simpa only [Filter.Frequently, not_not] using h
  have hp : ∀ᶠ i in l, ∃ x, x ∈ S i ∧ x ∈ B \ U := by
    filter_upwards [hfreq.eventually, hbound] with i hi hBi
    obtain ⟨x, hx, hxU⟩ := not_subset.mp hi
    exact ⟨x, hx, hBi hx, hxU⟩
  obtain ⟨v, hv⟩ := exists_eventual_selection hp
  obtain ⟨x, hx, hc⟩ := (hB.diff hU).exists_mapClusterPt_of_frequently
      (hv.frequently.mono fun _ h => h.2)
  exact hx.2 (hle (mem_familyClusterSet_of_mapClusterPt (hv.mono fun _ h => h.1) hc))

/-- A common compact bound and eventual preconnectedness imply that the
cluster set along an ultrafilter is preconnected. -/
theorem isPreconnected_familyClusterSet {l : Ultrafilter ι} {S : ι → Set X}
    [NormalSpace X] {B : Set X}
    (hB : IsCompact B) (hbound : ∀ᶠ i in l, S i ⊆ B)
    (hconn : ∀ᶠ i in l, IsPreconnected (S i)) :
    IsPreconnected (familyClusterSet l S) := by
  let L := familyClusterSet l S
  have hL : IsClosed L := isClosed_familyClusterSet _ _
  apply isPreconnected_closed_iff.mpr
  intro A D hA hD hcover hnonA hnonD
  by_contra hn
  have hdisj : Disjoint (L ∩ A) (L ∩ D) := by
    rw [Set.disjoint_left]
    exact fun x hx hx' => hn ⟨x, hx.1, hx.2, hx'.2⟩
  obtain ⟨U, V, hU, hV, hAU, hDV, huv⟩ :=
    normal_separation (hL.inter hA) (hL.inter hD) hdisj
  have hUL : L ⊆ U ∪ V := fun _ hx =>
    (hcover hx).elim (fun h => Or.inl (hAU ⟨hx, h⟩)) (fun h => Or.inr (hDV ⟨hx, h⟩))
  obtain ⟨x, hx⟩ := hnonA
  obtain ⟨z, hz⟩ := hnonD
  have hEU : ∀ᶠ i in l, (S i ∩ U).Nonempty :=
    (frequently_inter_of_mem_familyClusterSet hU hx.1 (hAU hx)).eventually
  have hEV : ∀ᶠ i in l, (S i ∩ V).Nonempty :=
    (frequently_inter_of_mem_familyClusterSet hV hz.1 (hDV hz)).eventually
  have hcover' := eventually_subset_of_cluster_subset hB hbound (hU.union hV) hUL
  obtain ⟨i, ⟨hiConn, hiUV⟩, hiU, hiV⟩ := ((hconn.and hcover').and (hEU.and hEV)).exists
  obtain ⟨_, _, hyU, hyV⟩ := hiConn U V hU hV hiUV hiU hiV
  exact Set.disjoint_left.mp huv hyU hyV

/-- A common compact bound and eventual connectedness imply a compact
connected cluster set along an ultrafilter. -/
theorem isCompact_isConnected_familyClusterSet {l : Ultrafilter ι} {S : ι → Set X}
    [T2Space X] [NormalSpace X] {B : Set X}
    (hB : IsCompact B) (hbound : ∀ᶠ i in l, S i ⊆ B)
    (hconn : ∀ᶠ i in l, IsConnected (S i)) :
    IsCompact (familyClusterSet l S) ∧ IsConnected (familyClusterSet l S) := by
  refine ⟨hB.of_isClosed_subset (isClosed_familyClusterSet _ _)
    (familyClusterSet_subset_of_eventually hB.isClosed hbound), ?_, ?_⟩
  · obtain ⟨v, hv⟩ := exists_eventual_selection (hconn.mono fun _ h => h.nonempty)
    have hvB : ∀ᶠ i in l, v i ∈ B := (hbound.and hv).mono fun _ h => h.1 h.2
    obtain ⟨x, _, hx⟩ := hB.exists_mapClusterPt_of_frequently hvB.frequently
    exact ⟨x, mem_familyClusterSet_of_mapClusterPt hv hx⟩
  · exact isPreconnected_familyClusterSet hB hbound (hconn.mono fun _ h => h.isPreconnected)

end RealAlgebraicSets
