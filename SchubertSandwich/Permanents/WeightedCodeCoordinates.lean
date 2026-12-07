import SchubertSandwich.Permanents.WeightedNetwork
import SchubertSandwich.Permanents.WeightedGraphFP

/-! # Flat coordinates of private binary-gadget vertices

The quotient and remainder queries of the graph program recover the edge, digit and
part of each private vertex. The same enumeration is used by the typed partial network.
-/

namespace Permanents

/-- The terminal network and the encoded graph have identical finite vertex counts. -/
def weightedCodeEquiv (n W : ℕ) (A : Matrix (Fin n) (Fin n) ℕ) :
    WeightedNetworkVertex n W (n * n) ≃
      Fin (weightedGraphOrder (weightedMatrixCode n W A)) :=
  (weightedNetworkEnumeration n W (n * n)).trans (finCongr (by
    simp only [weightedGraphOrder, weightedOrder_code, weightedWidth_code]))

/-- The encoded graph keeps every original vertex's natural number. -/
theorem weightedCodeEquiv_old (n W : ℕ) (A : Matrix (Fin n) (Fin n) ℕ) (i : Fin n) :
    (weightedCodeEquiv n W A (.inl i)).val = i.val := by
  simp [weightedCodeEquiv, weightedNetworkEnumeration_old]

/-- The encoded graph appends the private triples in edge and digit order. -/
theorem weightedCodeEquiv_private (n W : ℕ) (A : Matrix (Fin n) (Fin n) ℕ)
    (edge : Fin (n * n)) (stage : Fin W) (part : Fin 3) :
    (weightedCodeEquiv n W A (.inr (edge, stage, part))).val =
      n + 3 * (edge.val * W + stage.val) + part.val := by
  simp [weightedCodeEquiv, weightedNetworkEnumeration_private]

/-- Quotient and remainder recover the three labels of a private vertex. -/
theorem weightedPrivate_coordinates (W : ℕ) (edge : ℕ) (stage : Fin W) (part : Fin 3) :
    let code := 3 * (edge * W + stage.val) + part.val
    code / (3 * W) = edge ∧ code / 3 % W = stage.val ∧ code % 3 = part.val := by
  dsimp only
  have hw : 0 < W := Nat.zero_lt_of_lt stage.isLt
  have hp : part.val / 3 = 0 := Nat.div_eq_of_lt part.isLt
  have hrem : 3 * stage.val + part.val < 3 * W := by omega
  have hex : 3 * (edge * W + stage.val) + part.val =
      (3 * W) * edge + (3 * stage.val + part.val) := by ring
  constructor
  · rw [hex, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem, add_zero]
  constructor
  · rw [Nat.mul_add_div (by omega), hp, add_zero, Nat.mul_add_mod',
      Nat.mod_eq_of_lt stage.isLt]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt part.isLt]

/-- The canonical edge decoder gives the same row and column as quotient and remainder. -/
theorem weightedNetworkEdge_coordinates {n : ℕ} (edge : Fin (n * n)) :
    (weightedNetworkEdge (le_refl (n * n)) edge).1.val = edge.val / n ∧
      (weightedNetworkEdge (le_refl (n * n)) edge).2.val = edge.val % n := by
  constructor <;> rfl

end Permanents
