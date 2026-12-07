import SchubertSandwich.Permanents.OrientationBalanceAddressSpec
import SchubertSandwich.Permanents.OrientationInputBounds
import SchubertSandwich.Permanents.OrientationNumbering
import SchubertSandwich.Permanents.ExactlyOneSubdivisionBounds

/-! # The numbered, sign-balanced orientation graph -/

noncomputable section

namespace Permanents

open Complexity Complexity.SAT
open scoped Classical BigOperators

attribute [local irreducible] cnfClauseSystem orientationWireVertexEquiv orientationWireEdgeEquiv

private abbrev classicalSumEq (L R : Type*) : DecidableEq (L ⊕ R) :=
  @instDecidableEqSum L R (Classical.decEq L) (Classical.decEq R)

/-- A numbered graph with the wire's endpoints, targets and orientation count. -/
def BalancedWireRealization (wire : List Bool) (count : ℕ) : Prop :=
  ∃ (ends : Fin (balancedWireEdges wire) →
      Fin (balancedWireVertices wire) × Fin (balancedWireVertices wire))
    (targets : Fin (balancedWireVertices wire) → ℕ),
    (∀ e, (balancedWireLeftEndpoint wire e.val, balancedWireRightEndpoint wire e.val) =
      ((ends e).1.val, (ends e).2.val)) ∧
    (∀ v, balancedWireTarget wire v.val = targets v) ∧
    (∀ e, (ends e).1.val < balancedWireBoundary wire ∧
      balancedWireBoundary wire ≤ (ends e).2.val) ∧
    (∀ v, targets v ≤ 2 ∧ targets v ≤ orientationDegree ends v ∧
      orientationDegree ends v - targets v ≤ 2) ∧
    (∑ v, targets v) = balancedWireEdges wire ∧
    Even (∑ v : Fin (balancedWireVertices wire),
      if v.val < balancedWireBoundary wire then targets v else 0) ∧
    orientationCount ends targets = count

private theorem balancedWireRealization_of_numbering {L R E : Type*}
    [Fintype L] [Fintype R] [Fintype E] (wire : List Bool)
    (left : L ≃ Fin (orientationWireVertices wire)) (right : R ≃ Fin (orientationWireEdges wire))
    (old : E ≃ Fin (subdividedWireEdges wire)) (first : E → L) (last : E → R) (oldTarget : L → ℕ)
    (hleft : ∀ e, subdividedWireOldEndpoint wire (old e).val = (left (first e)).val)
    (hright : ∀ e, subdividedWireNewEndpoint wire (old e).val =
      orientationWireVertices wire + (right (last e)).val)
    (htarget : ∀ v, orientationWireTarget wire (left v).val = oldTarget v)
    (htotal : (∑ v, oldTarget v) = orientationWireEdges wire)
    (hdegree : ∀ vertex,
      let b := Sum.elim oldTarget (fun _ : R => 1) vertex
      let degree := @orientationDegree (L ⊕ R) E _ (classicalSumEq L R)
        (bipartiteEndpoints first last) vertex
      b ≤ 2 ∧ b ≤ degree ∧ degree - b ≤ 2) :
    BalancedWireRealization wire (@orientationCount (L ⊕ R) E _ (classicalSumEq L R)
      (bipartiteEndpoints first last)
      (Sum.elim oldTarget (fun _ : R => 1))) := by
  let δ := balancedWireDelta wire
  let vertex : (L ⊕ Fin δ) ⊕ (R ⊕ Fin δ) ≃ Fin (balancedWireVertices wire) :=
    signBalancedVertexNumbering left right
  let edge : E ⊕ Fin δ ≃ Fin (balancedWireEdges wire) := signBalancedEdgeNumbering old
  let ends := signBalancedEndpoints (δ := δ) first last
  let target := signBalancedTarget (δ := δ) oldTarget (fun _ : R => 1)
  let numbered := numberedEndpoints vertex edge ends
  let targets := target ∘ vertex.symm
  refine ⟨numbered, targets, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    change (balancedWireLeftEndpoint wire i.val, balancedWireRightEndpoint wire i.val) =
      ((numberedEndpoints vertex edge ends i).1.val, (numberedEndpoints vertex edge ends i).2.val)
    rw [← edge.apply_symm_apply i, numberedEndpoints_at]
    exact balancedWireEndpoints_readback wire left right old first last hleft hright (edge.symm i)
  · intro i
    change balancedWireTarget wire i.val = target (vertex.symm i)
    have h := balancedWireTarget_readback wire left right oldTarget htarget (vertex.symm i)
    change balancedWireTarget wire (vertex (vertex.symm i)).val = target (vertex.symm i) at h
    rw [vertex.apply_symm_apply] at h
    exact h
  · intro i
    change (numberedEndpoints vertex edge ends i).1.val < balancedWireBoundary wire ∧
      balancedWireBoundary wire ≤ (numberedEndpoints vertex edge ends i).2.val
    rw [← edge.apply_symm_apply i, numberedEndpoints_at]
    let e := edge.symm i
    change (vertex (.inl (Sum.map first id e))).val < balancedWireBoundary wire ∧
      balancedWireBoundary wire ≤ (vertex (.inr (Sum.map last id e))).val
    refine ⟨(balancedWireAddress_left wire left right _).mpr ⟨_, rfl⟩, le_of_not_gt ?_⟩
    intro h
    obtain ⟨_, he⟩ := (balancedWireAddress_left wire left right _).mp h
    exact Sum.inr_ne_inl he
  · intro i
    let v := vertex.symm i
    have hDegree := orientationDegree_numbering vertex edge ends v
    change orientationDegree numbered (vertex (vertex.symm i)) = orientationDegree ends v at hDegree
    rw [Equiv.apply_symm_apply] at hDegree
    change target v ≤ 2 ∧ target v ≤ orientationDegree numbered i ∧
      orientationDegree numbered i - target v ≤ 2
    rw [hDegree]
    exact signBalancedBounds first last oldTarget (fun _ => 1) hdegree v
  · change (∑ v, (target ∘ vertex.symm) v) = _
    rw [orientationTargetSum_numbering vertex target, signBalancedTarget_sum]
    have hR := (Fintype.card_congr right).trans (Fintype.card_fin _)
    rw [htotal, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hR]
    change orientationWireEdges wire + orientationWireEdges wire + δ =
      2 * orientationWireEdges wire + δ
    omega
  · have hsum := balancedWireLeftTargets_sum wire left right oldTarget (fun _ => 1)
    change (∑ v : Fin (balancedWireVertices wire),
      if v.val < balancedWireBoundary wire then targets v else 0) = _ at hsum
    rw [hsum, Nat.even_iff, Fintype.sum_sum_type]
    change ((∑ v : L, oldTarget v) + ∑ _ : Fin δ, (1 : ℕ)) % 2 = 0
    have hpad : (∑ _ : Fin δ, (1 : ℕ)) = δ := by simp
    rw [htotal, hpad]
    change (orientationWireEdges wire + orientationWireEdges wire % 2) % 2 = 0
    omega
  · exact (orientationCount_numbering vertex edge ends target).trans
      (signBalancedOrientation_count first last oldTarget (fun _ => 1))

/-- The balanced encoding agrees with the typed subdivision and has an even left target sum. -/
theorem balancedOrientationWire_spec (n : ℕ) (f : CNF) (hwidth : CNFInWidth n f)
    (s : ℕ) (hs : 0 < s)
    (harity : ∀ clause, 1 ≤ fibreCount (cnfClauseSystem n f hwidth).clause clause ∧
      fibreCount (cnfClauseSystem n f hwidth).clause clause ≤ 3) :
    let system := cnfClauseSystem n f hwidth
    let wire := pair (boundedCNFCode n f) (List.replicate s true)
    BalancedWireRealization wire
      (orientationCount (subdivisionEndpoints (system.orientationEndpoints s))
        (subdivisionTarget (system.orientationTargets s))) := by
  let system := cnfClauseSystem n f hwidth
  let wire := pair (boundedCNFCode n f) (List.replicate s true)
  let left := orientationWireVertexEquiv n f s hwidth
  let right := orientationWireEdgeEquiv n f s hwidth
  let old := orientationWireSubdivisionEdgeEquiv n f s hwidth
  let first (e : system.OrientationEdge s × Bool) := if e.2 then
    (system.orientationEndpoints s e.1).2 else (system.orientationEndpoints s e.1).1
  let last (e : system.OrientationEdge s × Bool) := e.1
  have htotal : (∑ v, system.orientationTargets s v) = orientationWireEdges wire :=
    (system.orientationTargets_sum s hs (fun c => (harity c).1)).trans
      (orientationWireEdges_code n f s hwidth).symm
  have hends : bipartiteEndpoints first last =
      subdivisionEndpoints (system.orientationEndpoints s) := rfl
  have htarget : Sum.elim (system.orientationTargets s)
      (fun _ : system.OrientationEdge s => 1) =
      subdivisionTarget (system.orientationTargets s) := rfl
  let V := system.OrientationVertex s ⊕ system.OrientationEdge s
  let E := system.OrientationEdge s × Bool
  let decision := classicalSumEq (system.OrientationVertex s) (system.OrientationEdge s)
  have hdecision : decision = Classical.decEq V := by
    funext i j
    exact Subsingleton.elim _ _
  have hdegree (v : V) :
      let b := Sum.elim (system.orientationTargets s) (fun _ => 1) v
      let degree := @orientationDegree V E _ decision (bipartiteEndpoints first last) v
      b ≤ 2 ∧ b ≤ degree ∧ degree - b ≤ 2 := by
    dsimp only
    rw [hends, htarget, hdecision]
    exact system.subdivisionTarget_degree_bounds s hs harity v
  have h : BalancedWireRealization wire (@orientationCount V E _ decision
      (bipartiteEndpoints first last) (Sum.elim (system.orientationTargets s) (fun _ => 1))) :=
    balancedWireRealization_of_numbering wire left right old first last
      (system.orientationTargets s) (fun e => subdividedWireOldEndpoint_code n f s hwidth e.1 e.2)
      (fun e => subdividedWireNewEndpoint_code n f s hwidth e.1 e.2)
      (orientationWireTarget_readback n f s hwidth) htotal hdegree
  rw [hends, htarget, hdecision] at h
  exact h

/-- A valid formula yields the numbered balanced graph with the original subdivision count. -/
theorem satBalancedInput_spec (n : ℕ) (f : CNF) (hwidth : CNFInWidth n f)
    (hthree : CNFThree f) (s : ℕ) (hs : 0 < s) :
    let system := exactlyOneClauseSystem n f hwidth
    let wire := satOrientationWire (pair (boundedCNFCode n f) (List.replicate s true))
    BalancedWireRealization wire
      (orientationCount (subdivisionEndpoints (system.orientationEndpoints s))
        (subdivisionTarget (system.orientationTargets s))) := by
  rw [satOrientationWire_code n f hthree s]
  exact balancedOrientationWire_spec (exactlyOneCNF n f).1 (exactlyOneCNF n f).2
    (exactlyOneCNF_inWidth n f hwidth) s hs (exactlyOneClauseSystem_spec n f hwidth).2.2.2

end Permanents
