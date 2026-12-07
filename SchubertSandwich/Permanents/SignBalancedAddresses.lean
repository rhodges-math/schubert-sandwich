import SchubertSandwich.Permanents.SignBalancedBounds
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Numbering the two graph parts and the added edges -/

namespace Permanents

variable {L R E : Type*} {l r e δ : ℕ}

/-- Number old and fresh vertices in order within the two consecutive parts. -/
def signBalancedVertexNumbering (left : L ≃ Fin l) (right : R ≃ Fin r) :
    (L ⊕ Fin δ) ⊕ (R ⊕ Fin δ) ≃ Fin (l + r + 2 * δ) :=
  (((left.sumCongr (Equiv.refl _)).trans finSumFinEquiv).sumCongr
    ((right.sumCongr (Equiv.refl _)).trans finSumFinEquiv)).trans
      (finSumFinEquiv.trans (finCongr (by omega)))

/-- The old left part keeps its original addresses. -/
@[simp] theorem signBalancedAddress_oldLeft (left : L ≃ Fin l) (right : R ≃ Fin r) (v : L) :
    (signBalancedVertexNumbering (δ := δ) left right (.inl (.inl v))).val = (left v).val := by
  simp [signBalancedVertexNumbering, finSumFinEquiv_apply_left]

/-- The fresh left part starts after the old left part. -/
@[simp] theorem signBalancedAddress_newLeft (left : L ≃ Fin l) (right : R ≃ Fin r) (v : Fin δ) :
    (signBalancedVertexNumbering left right (.inl (.inr v))).val = l + v.val := by
  simp [signBalancedVertexNumbering, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

/-- The old right part starts after both left blocks. -/
@[simp] theorem signBalancedAddress_oldRight (left : L ≃ Fin l) (right : R ≃ Fin r) (v : R) :
    (signBalancedVertexNumbering (δ := δ) left right (.inr (.inl v))).val =
      l + δ + (right v).val := by
  simp [signBalancedVertexNumbering, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

/-- The fresh right part is the final block of vertex addresses. -/
@[simp] theorem signBalancedAddress_newRight (left : L ≃ Fin l) (right : R ≃ Fin r) (v : Fin δ) :
    (signBalancedVertexNumbering left right (.inr (.inr v))).val = l + δ + r + v.val := by
  simp [signBalancedVertexNumbering, finSumFinEquiv_apply_right, Nat.add_assoc]

/-- Keep the old edge addresses and append the fresh edge block. -/
def signBalancedEdgeNumbering (old : E ≃ Fin e) : E ⊕ Fin δ ≃ Fin (e + δ) :=
  (old.sumCongr (Equiv.refl _)).trans finSumFinEquiv

/-- The old edges keep their original addresses. -/
@[simp] theorem signBalancedAddress_oldEdge (old : E ≃ Fin e) (edge : E) :
    (signBalancedEdgeNumbering (δ := δ) old (.inl edge)).val = (old edge).val := by
  simp [signBalancedEdgeNumbering, finSumFinEquiv_apply_left]

/-- The fresh edges are appended after all old edges. -/
@[simp] theorem signBalancedAddress_newEdge (old : E ≃ Fin e) (edge : Fin δ) :
    (signBalancedEdgeNumbering old (.inr edge)).val = e + edge.val := by
  simp [signBalancedEdgeNumbering, finSumFinEquiv_apply_right]

end Permanents
