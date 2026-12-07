import SchubertSandwich.Permanents.WeightedNetworkStep
import SchubertSandwich.Permanents.SignedPermanentReindex

/-! # Exact counting in partial binary networks

Replacing the next edge preserves its permanent by private-vertex contraction. Induction
over the row-major entries proves the count identity for every partial network, including
the complete network and the zero-dimensional matrix.
-/

namespace Permanents

private theorem network_next_entry {n : ℕ} (W count : ℕ) (hcount : count + 1 ≤ n * n)
    (A : Matrix (Fin n) (Fin n) ℕ) :
    let ij := weightedNetworkEdge hcount (Fin.last count)
    weightedNetworkMatrix W count (by omega) A (.inl ij.1) (.inl ij.2) = A ij.1 ij.2 := by
  dsimp only
  have hc := weightedNetworkEdge_code hcount (Fin.last count)
  change (if (weightedNetworkEdge hcount (Fin.last count)).1.val * n +
    (weightedNetworkEdge hcount (Fin.last count)).2.val < count then _ else _) = _
  rw [hc]
  simp

/-- Every partial binary network has the permanent of the original nonnegative matrix. -/
theorem permanent_weightedNetworkMatrix {n : ℕ} (W count : ℕ) (hcount : count ≤ n * n)
    (A : Matrix (Fin n) (Fin n) ℕ) (hfit : ∀ i j, A i j < 2 ^ W) :
    permanent (weightedNetworkMatrix W count hcount A) = permanent A := by
  induction count with
  | zero =>
    let e : Fin n ≃ WeightedNetworkVertex n W 0 :=
      { toFun := Sum.inl
        invFun := Sum.elim id (fun vertex => Fin.elim0 vertex.1)
        left_inv := fun _ => rfl
        right_inv := fun vertex => by
          cases vertex with
          | inl i => rfl
          | inr vertex => exact Fin.elim0 vertex.1 }
    have hm : (weightedNetworkMatrix W 0 hcount A).submatrix e e = A := by
      funext i j
      exact weightedNetworkMatrix_zero W A i j
    exact (permanent_reindex _ e e).symm.trans (congrArg permanent hm)
  | succ count ih =>
    let ij := weightedNetworkEdge hcount (Fin.last count)
    let bits := Nat.toBitsLE W (A ij.1 ij.2)
    let old := weightedNetworkMatrix W count (show count ≤ n * n by omega) A
    let e := weightedNetworkStepEquiv W count hcount A
    have hselected : old (.inl ij.1) (.inl ij.2) = A ij.1 ij.2 :=
      network_next_entry W count hcount A
    have hrow : Function.update (old (.inl ij.1)) (.inl ij.2) (A ij.1 ij.2) =
        old (.inl ij.1) := by
      simpa only [hselected] using Function.update_eq_self (.inl ij.2) (old (.inl ij.1))
    calc
      _ = permanent ((weightedNetworkMatrix W (count + 1) hcount A).submatrix e e) :=
        (permanent_reindex _ e e).symm
      _ = permanent (binaryEdgeExpansion bits old (.inl ij.1) (.inl ij.2)) :=
        congrArg permanent (weightedNetwork_step_matrix W count hcount A)
      _ = permanent (old.updateRow (.inl ij.1) (Function.update (old (.inl ij.1))
          (.inl ij.2) (Nat.fromBitsLE bits))) := permanent_binaryEdgeExpansion _ _ _ _
      _ = permanent old := by
        have hv : Nat.fromBitsLE bits = A ij.1 ij.2 := by
          change Nat.fromBitsLE (Nat.toBitsLE W (A ij.1 ij.2)) = A ij.1 ij.2
          rw [Nat.fromBitsLE_toBitsLE_mod, Nat.mod_eq_of_lt (hfit ij.1 ij.2)]
        rw [hv]
        exact congrArg permanent ((congrArg (old.updateRow (.inl ij.1)) hrow).trans
          (Matrix.updateRow_eq_self old (.inl ij.1)))
      _ = permanent A := ih (by omega)

end Permanents
