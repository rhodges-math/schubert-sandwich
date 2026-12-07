import SchubertSandwich.RelativizedClasses.ZimandHardness
import Mathlib.Data.List.OfFn

/-! # Oracle gates for the possible length of an already computed word -/

namespace RelativizedClasses

open Complexity

/-- The payload bits are followed by one length flag per possible word length. -/
def oraclePrefixWidth (width : ℕ) : ℕ := width + (width + 1)

/-- The circuit has its input ports, one zero, and three gates per length. -/
def oraclePrefixGates (width : ℕ) : ℕ := oraclePrefixWidth width + 1 + 3 * (width + 1)

/-- The gates ask each possible prefix and select it with the corresponding length flag. -/
def oraclePrefixGate (width : ℕ) (i : Fin (oraclePrefixGates width)) :
    OracleGate (oraclePrefixWidth width) i.val := by
  let inputs := oraclePrefixWidth width
  by_cases hi : i.val < inputs
  · exact .input ⟨i.val, hi⟩
  by_cases hv : i.val = inputs
  · exact .constant false
  let off := i.val - inputs - 1
  let len := off / 3
  have hindex : inputs < i.val := by omega
  have ho : off < 3 * (width + 1) := by
    have h := i.isLt
    change i.val < inputs + 1 + 3 * (width + 1) at h
    dsimp [off]
    omega
  have hlen : len < width + 1 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr (by omega)
  by_cases hm₀ : off % 3 = 0
  · exact .query (List.ofFn fun j : Fin len => ⟨j.val, by
      have hj := j.isLt
      dsimp [inputs, oraclePrefixWidth] at hindex
      omega⟩)
  by_cases hm₁ : off % 3 = 1
  · exact .conj ⟨i.val - 1, by omega⟩ ⟨width + len, by
      dsimp [inputs, oraclePrefixWidth] at hindex
      omega⟩
  exact .disj ⟨i.val - 3, by omega⟩ ⟨i.val - 1, by omega⟩

/-- A fixed fan-in oracle circuit for the prefix designated by the length flags. -/
abbrev oraclePrefixMux (width : ℕ) : OracleCircuit (oraclePrefixWidth width) where
  gateCount := oraclePrefixGates width
  gate := oraclePrefixGate width
  output := Fin.last (oraclePrefixGates width - 1) |>.cast (by unfold oraclePrefixGates; omega)

/-- The fused circuit costs at most its gate count times one plus the maximal query length. -/
theorem oraclePrefixMux_size_le (width : ℕ) :
    (oraclePrefixMux width).size ≤ oraclePrefixGates width * (width + 1) := by
  unfold OracleCircuit.size
  change oraclePrefixGates width + ∑ i : Fin (oraclePrefixGates width), _ ≤ _
  calc
    _ ≤ oraclePrefixGates width + ∑ _i : Fin (oraclePrefixGates width), width := by
      gcongr with i
      change _ ≤ width
      unfold oraclePrefixMux oraclePrefixGate
      dsimp only
      split
      · exact Nat.zero_le _
      · split
        · exact Nat.zero_le _
        · split
          · change (List.ofFn _).length ≤ width
            rw [List.length_ofFn]
            have his := i.isLt
            unfold oraclePrefixGates at his
            omega
          · split <;> exact Nat.zero_le _
    _ = _ := by simp [Nat.mul_add, Nat.add_comm]

end RelativizedClasses
