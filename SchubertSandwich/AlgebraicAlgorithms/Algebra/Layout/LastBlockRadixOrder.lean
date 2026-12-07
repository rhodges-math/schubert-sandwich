import SchubertSandwich.PolynomialSystems.Elimination.LastBlockEquiv
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.DenseExponentFrame

/-! # The coefficient address permutation for a final quantifier block -/

namespace PolynomialSystems

variable {a k : ℕ}

/-- Fiber coordinates first, then the earlier quantifier coordinates and the free coordinate. -/
abbrev lastBlockFiberOrder (a k : ℕ) : Fin (a + k + 1) ≃ Fin (k + (a + 1)) :=
  (lastBlockEquiv a k).trans finSumFinEquiv

/-- A base variable follows the entire fiber block in radix order. -/
theorem lastBlockFiberOrder_base (i : Fin a) :
    (lastBlockFiberOrder a k ((i.castAdd k).castAdd 1)).val = k + i.val := by
  simp [lastBlockEquiv, Equiv.sumCongr, Equiv.sumComm, Equiv.sumAssoc]

/-- A fiber variable keeps its within-block index in radix order. -/
theorem lastBlockFiberOrder_fiber (i : Fin k) :
    (lastBlockFiberOrder a k ((i.natAdd a).castAdd 1)).val = i.val := by
  simp [lastBlockEquiv, Equiv.sumCongr, Equiv.sumComm, Equiv.sumAssoc]

/-- The single free variable follows both the fiber and base blocks. -/
theorem lastBlockFiberOrder_free :
    (lastBlockFiberOrder a k ((0 : Fin 1).natAdd (a + k))).val = k + a := by
  simp [lastBlockEquiv, Equiv.sumCongr, Equiv.sumComm, Equiv.sumAssoc]

/-- Undo the coefficient permutation of the three coordinate groups. -/
def lastBlockSourceAddress (base a k slot : ℕ) : ℕ :=
  slot / base ^ k % base ^ a + base ^ a * (slot % base ^ k + base ^ k * (slot / base ^ k /
    base ^ a))

/-- A fiber-first address puts the three radix blocks in their original positions. -/
theorem lastBlockSourceAddress_apply {base a k x y z : ℕ} (hB : 0 < base)
    (hx : x < base ^ k) (hy : y < base ^ a) :
    lastBlockSourceAddress base a k (x + base ^ k * (y + base ^ a * z)) =
      y + base ^ a * (x + base ^ k * z) := by
  have hk : 0 < base ^ k := Nat.pow_pos hB
  have ha : 0 < base ^ a := Nat.pow_pos hB
  unfold lastBlockSourceAddress
  have hdivide : (x + base ^ k * (y + base ^ a * z)) / base ^ k = y + base ^ a * z := by
    rw [Nat.add_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt hx, Nat.add_zero]
  have hdivideBase : (y + base ^ a * z) / base ^ a = z := by
    rw [Nat.add_comm, Nat.mul_add_div ha, Nat.div_eq_of_lt hy, Nat.add_zero]
  rw [hdivide, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hx,
    hdivideBase]

end PolynomialSystems
