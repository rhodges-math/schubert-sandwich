import Mathlib.Data.Fin.Embedding
import Mathlib.Order.Filter.Finite
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Separation.Regular

/-! # Connected components of images and compact limits

Continuous projection induces a surjection on components. A finite collection
of distinct components remains distinct under compact outer approximations
whose accumulation points all belong to the original set.
-/

namespace RealAlgebraicSets

open Set Filter
open scoped Topology

/-- Continuous images cannot have more connected components than their source. -/
theorem image_componentCount_le {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (s : Set X) {f : X → Y} (hf : ContinuousOn f s) :
    ENat.card (ConnectedComponents (f '' s)) ≤ ENat.card (ConnectedComponents s) := by
  let g : s → f '' s := Set.imageFactorization f s
  have hg : Continuous g :=
    (continuousOn_iff_continuous_domRestrict.mp hf).subtype_mk _
  obtain ⟨inv, hi⟩ := (hg.connectedComponentsMap_surjective
    Set.imageFactorization_surjective).hasRightInverse
  exact ENat.card_le_card_of_injective hi.injective

private theorem antitone_preconnected_iInter {X : Type*} [TopologicalSpace X]
    [T2Space X] [NormalSpace X] (K : ℕ → Set X) (hmono : Antitone K)
    (hK : ∀ n, IsCompact (K n)) (hconn : ∀ n, IsPreconnected (K n)) :
    IsPreconnected (⋂ n, K n) := by
  let L := ⋂ n, K n
  have hL : IsClosed L := isClosed_iInter fun n => (hK n).isClosed
  apply isPreconnected_closed_iff.mpr
  intro A B hA hB hcover hnonA hnonB
  by_contra hn
  have hdisj : Disjoint (L ∩ A) (L ∩ B) := by
    rw [Set.disjoint_left]
    exact fun x hxA hxB => hn ⟨x, hxA.1, hxA.2, hxB.2⟩
  obtain ⟨U, V, hU, hV, hAU, hBV, huv⟩ :=
    normal_separation (hL.inter hA) (hL.inter hB) hdisj
  have hLuv : L ⊆ U ∪ V := by
    intro x hx
    exact (hcover hx).elim (fun hxA => Or.inl (hAU ⟨hx, hxA⟩))
      (fun hxB => Or.inr (hBV ⟨hx, hxB⟩))
  have hstage : ∃ n, K n ⊆ U ∪ V := by
    by_contra! h
    let D := fun n => K n ∩ (U ∪ V)ᶜ
    have hDn (n : ℕ) : (D n).Nonempty := by
      obtain ⟨x, hx, hout⟩ := not_subset.mp (h n)
      exact ⟨x, hx, hout⟩
    have hclosed : IsClosed (U ∪ V)ᶜ := (hU.union hV).isClosed_compl
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D
      (fun n => inter_subset_inter_left _ (hmono (Nat.le_succ n))) hDn
      ((hK 0).inter_right hclosed) (fun n => (hK n).isClosed.inter hclosed)
    have hxL : x ∈ L := mem_iInter.mpr fun n => (mem_iInter.mp hx n).1
    exact (mem_iInter.mp hx 0).2 (hLuv hxL)
  obtain ⟨n, hn⟩ := hstage
  have hnU : (K n ∩ U).Nonempty := hnonA.mono fun _ hx => ⟨mem_iInter.mp hx.1 n, hAU hx⟩
  have hnV : (K n ∩ V).Nonempty := hnonB.mono fun _ hx => ⟨mem_iInter.mp hx.1 n, hBV hx⟩
  obtain ⟨x, _, hxU, hxV⟩ := hconn n U V hU hV hn hnU hnV
  exact Set.disjoint_left.mp huv hxU hxV

private theorem eventually_separate {X : Type*} [TopologicalSpace X]
    [T2Space X] [NormalSpace X] {Z B : Set X} {T : ℕ → Set X}
    (hB : IsCompact B) (hTB : ∀ n, T n ⊆ B)
    (hTlim : (⋂ n, closure (⋃ k ≥ n, T k)) ⊆ Z)
    {x y : X} (hx : ∀ n, x ∈ T n) (hxy : y ∉ connectedComponentIn Z x) :
    ∀ᶠ n in atTop, y ∉ connectedComponentIn (T n) x := by
  by_contra! h
  have hm (n : ℕ) : ∃ k ≥ n, y ∈ connectedComponentIn (T k) x := by
    by_contra! hn
    exact h ((eventually_ge_atTop n).mono fun k hk => hn k hk)
  let U (n : ℕ) := ⋃ k : {k : ℕ // n ≤ k ∧ y ∈ connectedComponentIn (T k) x},
    connectedComponentIn (T k) x
  let K := fun n => closure (U n)
  have hne (n : ℕ) : x ∈ U n ∧ y ∈ U n := by
    obtain ⟨k, hk, hy⟩ := hm n
    exact ⟨mem_iUnion.mpr ⟨⟨k, hk, hy⟩, mem_connectedComponentIn (hx k)⟩,
      mem_iUnion.mpr ⟨⟨k, hk, hy⟩, hy⟩⟩
  have hmono : Antitone K := fun n m hnm => closure_mono (by
    intro z hz
    obtain ⟨⟨k, hk, hy⟩, hz'⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨⟨k, hnm.trans hk, hy⟩, hz'⟩)
  have hKB (n : ℕ) : K n ⊆ B := closure_minimal (by
    intro z hz
    obtain ⟨k, hz⟩ := mem_iUnion.mp hz
    exact hTB k (connectedComponentIn_subset _ _ hz)) hB.isClosed
  have hKconn (n : ℕ) : IsPreconnected (K n) := by
    apply IsPreconnected.closure
    apply isPreconnected_iUnion
    · exact ⟨x, mem_iInter.mpr fun k => mem_connectedComponentIn (hx k)⟩
    · exact fun _ => isPreconnected_connectedComponentIn
  have hKlim : (⋂ n, K n) ⊆ Z := fun _ hz => hTlim (mem_iInter.mpr fun n =>
    closure_mono (fun p hp => by
      obtain ⟨k, hp⟩ := mem_iUnion.mp hp
      exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨k.2.1, connectedComponentIn_subset _ _ hp⟩⟩)
      (mem_iInter.mp hz n))
  have hconn := antitone_preconnected_iInter K hmono
    (fun n => hB.of_isClosed_subset isClosed_closure (hKB n)) hKconn
  exact hxy (hconn.subset_connectedComponentIn
    (mem_iInter.mpr fun n => subset_closure (hne n).1) hKlim
    (mem_iInter.mpr fun n => subset_closure (hne n).2))

/-- Points in distinct components of a limit give as many distinct components eventually
in compact outer approximations containing all those points. -/
theorem sample_card_le_of_compact_approximations {X : Type*} [TopologicalSpace X]
    [T2Space X] [NormalSpace X] {Z B : Set X} {T : ℕ → Set X}
    (hB : IsCompact B) (hTB : ∀ n, T n ⊆ B)
    (hTlim : (⋂ n, closure (⋃ k ≥ n, T k)) ⊆ Z)
    {ι : Type*} [Finite ι] (x : ι → X)
    (hsep : ∀ i j, i ≠ j → x j ∉ connectedComponentIn Z (x i))
    (hx : ∀ n i, x i ∈ T n) {c : ℕ}
    (hbound : ∀ n, ENat.card (ConnectedComponents (T n)) ≤ c) : Nat.card ι ≤ c := by
  have hevent : ∀ᶠ n in atTop, ∀ i j, i ≠ j →
      x j ∉ connectedComponentIn (T n) (x i) := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    · exact (eventually_separate hB hTB hTlim (fun n => hx n i) (hsep i j hij)).mono
        fun _ hn _ => hn
  obtain ⟨n, hn⟩ := hevent.exists
  let f : ι → ConnectedComponents (T n) := fun i => .mk ⟨x i, hx n i⟩
  have hi : Function.Injective f := by
    intro i j heq
    by_contra hne
    apply hn i j hne
    rw [connectedComponentIn_eq_image (hx n i)]
    exact ⟨⟨x j, hx n j⟩, ConnectedComponents.coe_eq_coe'.mp heq.symm, rfl⟩
  have hle := (ENat.card_le_card_of_injective hi).trans (hbound n)
  let := Fintype.ofFinite ι
  simpa [Nat.card_eq_fintype_card] using hle

/-- The absence of a finite sample of size `c + 1` gives a finite extended cardinal bound. -/
theorem enatCard_le_of_no_embedding (α : Type*) (c : ℕ)
    (hn : ¬ Nonempty (Fin (c + 1) ↪ α)) : ENat.card α ≤ c := by
  classical
  obtain hfin | hinf := finite_or_infinite α
  · let := Fintype.ofFinite α
    simp only [ENat.card_eq_coe_fintype_card, ENat.natCast_le_natCast]
    by_contra! h
    exact hn ⟨(Fin.castLEEmb h).trans (Fintype.equivFin α).symm.toEmbedding⟩
  · exact (hn ⟨Fin.valEmbedding.trans (Infinite.natEmbedding α)⟩).elim

end RealAlgebraicSets
