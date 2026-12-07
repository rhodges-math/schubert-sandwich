import SchubertSandwich.Paper.ParameterFP
import SchubertSandwich.SchubertIntersections.MonkPathBounds

/-! # The polynomial-bit coefficient cap

The reduced-expression crossing chain contributes the desired coefficient to a
divisor-word product. Each chain in the product is specified by its sequence of
transpositions, so the coefficient has a dimension-dependent cap.
-/

namespace Sandwich

open Schubert.FinPermutation SchubertIntersections Complexity LinearProgramming

/-- Every balanced input in the compact-incidence range satisfies the paper's `d^d` cap. -/
theorem coefficient_cap (n : ℕ) (hn : 2 ≤ n) (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) :
    SchubertIntersections.schubertCoefficient u v w ≤
      (2 * (n * n)) ^ (2 * (n * n)) := by
  have hchoose : n.choose 2 ≤ n * n := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hlargest : length w ≤ n.choose 2 := by
    rw [Nat.choose_two_right, ← length_revPerm_eq_half]
    have h := length_trans_revPerm_add w
    omega
  have hexponent : length u ≤ 2 * (n * n) := by
    have hw := hlargest.trans hchoose
    omega
  have hbase : 0 < 2 * (n * n) := by
    have hnpos : 0 < n := by omega
    exact Nat.mul_pos (by decide) (Nat.mul_pos hnpos hnpos)
  calc
    _ ≤ (n.choose 2) ^ length u := schubertCoefficient_le_monkPath_bound u v w
    _ ≤ (2 * (n * n)) ^ length u := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := Nat.pow_le_pow_right hbase hexponent

/-- The cap has at most a linear-in-dimension number of base-length bit blocks. -/
theorem coefficientCap_size_le (n : ℕ) :
    Nat.size (coefficientCap n) ≤
      coordinateDimension n * Nat.size (coordinateDimension n) + 1 := by
  apply Nat.size_le.mpr
  calc
    coefficientCap n ≤ (2 ^ Nat.size (coordinateDimension n)) ^ coordinateDimension n :=
      Nat.pow_le_pow_left (Nat.lt_size_self _).le _
    _ = 2 ^ (coordinateDimension n * Nat.size (coordinateDimension n)) := by
      rw [← pow_mul, Nat.mul_comm (Nat.size _)]
    _ < _ := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

/-- The generic count satisfies the binary-computable polynomial-bit degree cap. -/
theorem coefficientCap_spec :
    (∀ (n : ℕ), 2 ≤ n → ∀ (u v w : Equiv.Perm (Fin n)),
      length w = length u + length v →
      SchubertIntersections.schubertCoefficient u v w ≤
        coordinateDimension n ^ coordinateDimension n) ∧
    (∀ n : ℕ, coefficientCap n = coordinateDimension n ^ coordinateDimension n ∧
      Nat.size (coefficientCap n) ≤ coordinateDimension n * Nat.size (coordinateDimension n) + 1) ∧
    ∀ N : List Bool → ℕ, UnaryFn N →
      WordFn (fun x => 2 * coordinateDimension (N x) ^ 2 + 2)
        (fun x => (coefficientCap (N x) : ℤ)) := by
  refine ⟨coefficient_cap, ?_, ?_⟩
  · exact fun n => ⟨rfl, coefficientCap_size_le n⟩
  · intro N hN
    have hd := coordinateDimension_unary hN
    have hwidth : UnaryFn (fun x => 2 * coordinateDimension (N x) ^ 2 + 2) :=
      (((UnaryFn.const 2).mul (hd.mul hd)).add (UnaryFn.const 2)).of_eq
        (fun x => by rw [pow_two])
    exact coefficientCap_wordFn hN hwidth

end Sandwich
