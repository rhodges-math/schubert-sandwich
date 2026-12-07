import SchubertSandwich.Permanents.WeightedPrivateEntries
import SchubertSandwich.Permanents.WeightedEncodingRead

/-! # Partial networks for successive binary edge replacements

The original vertices are followed by one digit-indexed private block per processed
matrix entry. Processing entries in row-major order leaves all later entries unchanged.
-/

namespace Permanents

/-- Original vertices together with the private digit triples of the first entries. -/
abbrev WeightedNetworkVertex (n W count : ℕ) := Fin n ⊕ (Fin count × (Fin W × Fin 3))

/-- Decode a processed row-major entry as its original target and source. -/
def weightedNetworkEdge {n count : ℕ} (hcount : count ≤ n * n) (edge : Fin count) :
    Fin n × Fin n := finProdFinEquiv.symm ⟨edge.val, lt_of_lt_of_le edge.isLt hcount⟩

/-- The partial natural matrix after replacing the first count original entries. -/
def weightedNetworkMatrix {n : ℕ} (W count : ℕ) (hcount : count ≤ n * n)
    (A : Matrix (Fin n) (Fin n) ℕ) :
    Matrix (WeightedNetworkVertex n W count) (WeightedNetworkVertex n W count) ℕ
  | .inl i, .inl j => if i.val * n + j.val < count then
      ((Nat.toBitsLE W (A i j)).headD false).toNat else A i j
  | .inl i, .inr (edge, stage, part) =>
      if i = (weightedNetworkEdge hcount edge).1 ∧ stage.val = 0 ∧ 0 < part.val then 1 else 0
  | .inr (edge, stage, part), .inl j =>
      if part = 0 ∧ j = (weightedNetworkEdge hcount edge).2 then
        ((Nat.toBitsLE W (A (weightedNetworkEdge hcount edge).1
          (weightedNetworkEdge hcount edge).2))[stage.val + 1]?).getD false |>.toNat
      else 0
  | .inr (rowEdge, row, p), .inr (colEdge, col, q) =>
      if rowEdge = colEdge ∧ ((row.val = col.val ∧ p = q) ∨
        (row.val = col.val ∧ q = 0 ∧ p ≠ 0) ∨
        (p = 0 ∧ col.val = row.val + 1 ∧ q ≠ 0)) then 1 else 0

/-- Separating the last private block leaves the preceding network and one new gadget. -/
def weightedNetworkLast {n W count : ℕ} :
    WeightedNetworkVertex n W (count + 1) ≃
      WeightedNetworkVertex n W count ⊕ (Fin W × Fin 3) where
  toFun
    | .inl i => .inl (.inl i)
    | .inr (edge, vertex) =>
      Fin.lastCases (.inr vertex) (fun edge => .inl (.inr (edge, vertex))) edge
  invFun
    | .inl (.inl i) => .inl i
    | .inl (.inr (edge, vertex)) => .inr (edge.castSucc, vertex)
    | .inr vertex => .inr (Fin.last count, vertex)
  left_inv vertex := by
    cases vertex with
    | inl i => rfl
    | inr vertex =>
      rcases vertex with ⟨edge, vertex⟩
      refine Fin.lastCases ?_ (fun edge => ?_) edge <;> simp
  right_inv vertex := by
    cases vertex with
    | inl old => cases old <;> simp
    | inr vertex => simp

/-- A finite enumeration preserves original vertices and uses consecutive private blocks. -/
def weightedNetworkEnumeration (n W count : ℕ) :
    WeightedNetworkVertex n W count ≃ Fin (n + 3 * (count * W)) :=
  ((Equiv.sumCongr (Equiv.refl (Fin n))
    ((Equiv.prodCongr (Equiv.refl (Fin count)) finProdFinEquiv).trans finProdFinEquiv)).trans
      finSumFinEquiv).trans (finCongr (by ring))

/-- The original vertex numbers are unchanged in the network enumeration. -/
theorem weightedNetworkEnumeration_old (n W count : ℕ) (i : Fin n) :
    (weightedNetworkEnumeration n W count (.inl i)).val = i.val := by
  simp [weightedNetworkEnumeration]

/-- Edge, stage and part give the consecutive row-major private-vertex number. -/
theorem weightedNetworkEnumeration_private (n W count : ℕ) (edge : Fin count)
    (stage : Fin W) (part : Fin 3) :
    (weightedNetworkEnumeration n W count (.inr (edge, stage, part))).val =
      n + 3 * (edge.val * W + stage.val) + part.val := by
  simp [weightedNetworkEnumeration, finProdFinEquiv]
  ring

/-- The partial network of order zero is the original matrix with an empty private summand. -/
theorem weightedNetworkMatrix_zero {n : ℕ} (W : ℕ) (A : Matrix (Fin n) (Fin n) ℕ)
    (i j : Fin n) : weightedNetworkMatrix W 0 (Nat.zero_le _) A (.inl i) (.inl j) = A i j := by
  simp [weightedNetworkMatrix]

/-- Reusing an old processed edge preserves its target and source. -/
theorem weightedNetworkEdge_castSucc {n count : ℕ} (hcount : count + 1 ≤ n * n)
    (edge : Fin count) :
    weightedNetworkEdge hcount edge.castSucc = weightedNetworkEdge (by omega) edge := by
  unfold weightedNetworkEdge
  congr 1

end Permanents
