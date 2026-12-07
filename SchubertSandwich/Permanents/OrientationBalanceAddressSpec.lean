import SchubertSandwich.Permanents.OrientationBalanceWire
import SchubertSandwich.Permanents.SignBalancedAddresses

/-! # Address correspondence after inserting the optional edge -/

namespace Permanents

open scoped BigOperators

variable {L R E : Type*} (wire : List Bool)
variable (left : L ≃ Fin (orientationWireVertices wire))
variable (right : R ≃ Fin (orientationWireEdges wire))
variable (old : E ≃ Fin (subdividedWireEdges wire))

private theorem balancedWireExtra_val (i : Fin (balancedWireDelta wire)) : i.val = 0 := by
  have hi := i.isLt
  have hδ : balancedWireDelta wire < 2 := Nat.mod_lt _ (by decide)
  omega

/-- The two raw endpoints agree with the typed balanced subdivision at every edge index. -/
theorem balancedWireEndpoints_readback (first : E → L) (last : E → R)
    (hl : ∀ e, subdividedWireOldEndpoint wire (old e).val = (left (first e)).val)
    (hr : ∀ e, subdividedWireNewEndpoint wire (old e).val =
      orientationWireVertices wire + (right (last e)).val)
    (edge : E ⊕ Fin (balancedWireDelta wire)) :
    let i := signBalancedEdgeNumbering old edge
    let vertex := signBalancedVertexNumbering (δ := balancedWireDelta wire) left right
    let ends := signBalancedEndpoints first last edge
    (balancedWireLeftEndpoint wire i.val, balancedWireRightEndpoint wire i.val) =
      ((vertex ends.1).val, (vertex ends.2).val) := by
  dsimp only
  rcases edge with e | i
  · simp only [signBalancedAddress_oldEdge, balancedWireLeftEndpoint, balancedWireRightEndpoint,
      ite_eq_left (old e).isLt, signBalancedEndpoints, bipartiteEndpoints, Sum.map_inl,
      signBalancedAddress_oldLeft, signBalancedAddress_oldRight, hl, hr]
    congr 1
    omega
  · have hi := balancedWireExtra_val wire i
    simp only [signBalancedAddress_newEdge, balancedWireLeftEndpoint, balancedWireRightEndpoint,
      signBalancedEndpoints, bipartiteEndpoints, Sum.map_inr, id_eq, signBalancedAddress_newLeft,
      signBalancedAddress_newRight, hi, Nat.add_zero, lt_irrefl, ite_false]
    unfold subdividedWireVertices
    congr 1
    omega

/-- The raw targets give the prescribed values in each of the four vertex blocks. -/
theorem balancedWireTarget_readback (target : L → ℕ)
    (ht : ∀ v, orientationWireTarget wire (left v).val = target v)
    (vertex : (L ⊕ Fin (balancedWireDelta wire)) ⊕ (R ⊕ Fin (balancedWireDelta wire))) :
    let index := signBalancedVertexNumbering left right vertex
    balancedWireTarget wire index.val = signBalancedTarget target (fun _ => 1) vertex := by
  dsimp only
  rcases vertex with (v | i) | (v | i)
  · simp only [signBalancedAddress_oldLeft, balancedWireTarget, ite_eq_left (left v).isLt,
      signBalancedTarget, Sum.elim_inl, ht]
  · have hi := i.isLt
    have hno : ¬orientationWireVertices wire + i.val < orientationWireVertices wire := by omega
    have hin : orientationWireVertices wire + i.val <
        subdividedWireVertices wire + balancedWireDelta wire := by
      unfold subdividedWireVertices
      omega
    simp only [signBalancedAddress_newLeft, balancedWireTarget, ite_eq_right hno,
      ite_eq_left hin, signBalancedTarget, Sum.elim_inl, Sum.elim_inr]
  · have hv := (right v).isLt
    have hno : ¬orientationWireVertices wire + balancedWireDelta wire + (right v).val <
        orientationWireVertices wire := by omega
    have hin : orientationWireVertices wire + balancedWireDelta wire + (right v).val <
        subdividedWireVertices wire + balancedWireDelta wire := by
      unfold subdividedWireVertices
      omega
    simp only [signBalancedAddress_oldRight, balancedWireTarget, ite_eq_right hno,
      ite_eq_left hin, signBalancedTarget, Sum.elim_inl, Sum.elim_inr]
  · have hno : ¬orientationWireVertices wire + balancedWireDelta wire + orientationWireEdges wire +
        i.val < orientationWireVertices wire := by omega
    have hout : ¬orientationWireVertices wire + balancedWireDelta wire + orientationWireEdges wire +
        i.val < subdividedWireVertices wire + balancedWireDelta wire := by
      unfold subdividedWireVertices
      omega
    simp only [signBalancedAddress_newRight, balancedWireTarget, ite_eq_right hno,
      ite_eq_right hout, signBalancedTarget, Sum.elim_inr]

/-- The initial block of raw addresses consists exactly of the two left parts. -/
theorem balancedWireAddress_left
    (vertex : (L ⊕ Fin (balancedWireDelta wire)) ⊕ (R ⊕ Fin (balancedWireDelta wire))) :
    (signBalancedVertexNumbering left right vertex).val < balancedWireBoundary wire ↔
      ∃ v, vertex = Sum.inl v := by
  rcases vertex with (v | i) | (v | i)
  · refine ⟨fun _ => ⟨_, rfl⟩, fun _ => ?_⟩
    have hv := (left v).isLt
    rw [signBalancedAddress_oldLeft, balancedWireBoundary]
    omega
  · refine ⟨fun _ => ⟨_, rfl⟩, fun _ => ?_⟩
    have hi := i.isLt
    rw [signBalancedAddress_newLeft, balancedWireBoundary]
    omega
  · refine ⟨fun h => ?_, fun ⟨_, he⟩ => (Sum.inr_ne_inl he).elim⟩
    rw [signBalancedAddress_oldRight, balancedWireBoundary] at h
    omega
  · refine ⟨fun h => ?_, fun ⟨_, he⟩ => (Sum.inr_ne_inl he).elim⟩
    rw [signBalancedAddress_newRight, balancedWireBoundary] at h
    omega

/-- The left-address sum is exactly the target sum in the enlarged left part. -/
theorem balancedWireLeftTargets_sum [Fintype L] [Fintype R]
    (bLeft : L → ℕ) (bRight : R → ℕ) :
    let number : (L ⊕ Fin (balancedWireDelta wire)) ⊕ (R ⊕ Fin (balancedWireDelta wire)) ≃
        Fin (balancedWireVertices wire) := signBalancedVertexNumbering left right
    (∑ v : Fin (balancedWireVertices wire), if v.val < balancedWireBoundary wire then
      signBalancedTarget bLeft bRight (number.symm v) else 0) =
      ∑ v : L ⊕ Fin (balancedWireDelta wire), Sum.elim bLeft (fun _ => 1) v := by
  let number : (L ⊕ Fin (balancedWireDelta wire)) ⊕ (R ⊕ Fin (balancedWireDelta wire)) ≃
      Fin (balancedWireVertices wire) := signBalancedVertexNumbering left right
  let value (v : Fin (balancedWireVertices wire)) :=
    if v.val < balancedWireBoundary wire then signBalancedTarget bLeft bRight (number.symm v) else 0
  change (∑ v, value v) = _
  have hL (v : L ⊕ Fin (balancedWireDelta wire)) :
      (number (.inl v)).val < balancedWireBoundary wire :=
    (balancedWireAddress_left wire left right (.inl v)).mpr ⟨v, rfl⟩
  have hR (v : R ⊕ Fin (balancedWireDelta wire)) :
      ¬(number (.inr v)).val < balancedWireBoundary wire := by
    intro hv
    obtain ⟨_, he⟩ := (balancedWireAddress_left wire left right (.inr v)).mp hv
    exact Sum.inr_ne_inl he
  calc
    _ = ∑ v, value (number v) := (Equiv.sum_comp number value).symm
    _ = _ := by
      rw [Fintype.sum_sum_type]
      simp only [value, Equiv.symm_apply_apply, hL, hR, ite_true, ite_false, signBalancedTarget,
        Sum.elim_inl, Finset.sum_const_zero, Nat.add_zero]

end Permanents
