import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Topology.Connected.Basic

/-! # Chains in finite closed covers -/

namespace RealAlgebraicSets

open Set

private def intersectionGraph {ι X : Type*} (piece : ι → Set X) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ (piece i ∩ piece j).Nonempty
  symm := ⟨fun i j h => ⟨h.1.symm, inter_comm (piece i) (piece j) ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem intersectionGraph_reachable {ι X : Type*} [Finite ι] [TopologicalSpace X]
    (piece : ι → Set X) (hclosed : ∀ i, IsClosed (piece i))
    (hconn : IsPreconnected (⋃ i, piece i)) {i j : ι}
    (hi : (piece i).Nonempty) (hj : (piece j).Nonempty) :
    (intersectionGraph piece).Reachable i j := by
  classical
  let G := intersectionGraph piece
  let L := ⋃ l : {k // G.Reachable i k}, piece l.val
  let R := ⋃ r : {k // ¬G.Reachable i k}, piece r.val
  have hL : IsClosed L := isClosed_iUnion_of_finite fun k => hclosed k.val
  have hR : IsClosed R := isClosed_iUnion_of_finite fun k => hclosed k.val
  have hdisj : ∀ x ∈ L, x ∉ R := by
    intro x hx hx'
    obtain ⟨l, hl⟩ := mem_iUnion.mp hx
    obtain ⟨r, hr⟩ := mem_iUnion.mp hx'
    have hne : l.val ≠ r.val := fun h => r.property (h ▸ l.property)
    have hadj : G.Adj l.val r.val := ⟨hne, ⟨x, hl, hr⟩⟩
    exact r.property (l.property.trans hadj.reachable)
  have hcover : (⋃ k, piece k) ⊆ L ∪ R := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    by_cases h : G.Reachable i k
    · exact Or.inl (mem_iUnion.mpr ⟨⟨k, h⟩, hk⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k, h⟩, hk⟩)
  have hcover' : (⋃ k, piece k) ⊆ Rᶜ ∪ Lᶜ := by
    intro x hx
    by_cases h : x ∈ L
    · exact Or.inl (hdisj x h)
    · exact Or.inr h
  by_contra! hnr
  obtain ⟨p, hp⟩ := hi
  obtain ⟨q, hq⟩ := hj
  have hp' : p ∈ L := mem_iUnion.mpr ⟨⟨i, SimpleGraph.Reachable.rfl⟩, hp⟩
  have hq' : q ∈ R := mem_iUnion.mpr ⟨⟨j, hnr⟩, hq⟩
  obtain ⟨x, hx, hxr, hxl⟩ := hconn Rᶜ Lᶜ hR.isOpen_compl hL.isOpen_compl hcover'
    ⟨p, mem_iUnion.mpr ⟨i, hp⟩, hdisj p hp'⟩
    ⟨q, mem_iUnion.mpr ⟨j, hq⟩, fun h => hdisj q h hq'⟩
  exact (hcover hx).elim hxl hxr

/-- Two nonempty members of a finite closed cover of a preconnected set
can be linked through at most one visit to each member. -/
theorem exists_short_intersection_chain {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    (piece : ι → Set X) (hclosed : ∀ i, IsClosed (piece i))
    (hconn : IsPreconnected (⋃ i, piece i)) {i j : ι}
    (hi : (piece i).Nonempty) (hj : (piece j).Nonempty) :
    ∃ (n : ℕ) (seq : Fin (n + 1) → ι), n < Fintype.card ι ∧
      seq 0 = i ∧ seq (Fin.last n) = j ∧
      ∀ k : Fin n, (piece (seq k.castSucc) ∩ piece (seq k.succ)).Nonempty := by
  classical
  obtain ⟨walk⟩ := intersectionGraph_reachable piece hclosed hconn hi hj
  let path := walk.toPath
  let seq (k : Fin (path.val.length + 1)) := path.val.getVert k
  refine ⟨path.val.length, seq, path.property.length_lt, ?_, ?_, ?_⟩
  · exact path.val.getVert_zero
  · exact path.val.getVert_length
  · intro k
    exact (path.val.adj_getVert_succ k.isLt).2

end RealAlgebraicSets
