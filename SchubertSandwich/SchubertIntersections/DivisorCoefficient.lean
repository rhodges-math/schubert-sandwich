import SchubertSandwich.SchubertIntersections.ChainRecursion
import SchubertSandwich.SchubertIntersections.CoefficientSymmetry
import SchubertSandwich.SchubertIntersections.IdentityCoefficient
import SchubertSandwich.SchubertIntersections.MonkCutConvolution
import SchubertSandwich.SchubertIntersections.MonkPathExpansion
import SchubertSandwich.SchubertIntersections.PolynomialCoefficients
import SchubertSandwich.SchubertPolynomials.Products.SpacedCuts

/-! # Simple-factor formulas for the generic count -/

noncomputable section

namespace SchubertIntersections

open Schubert.FinPermutation SchubertPolynomial
open scoped BigOperators Classical

private theorem monkCover_one_iff {n : ℕ} (cut : Fin (n - 1)) (y : Equiv.Perm (Fin n)) :
    MonkCover cut 1 y ↔ y = adjacentTransposition (adjacentPositionOfIndex cut) := by
  have h := monkCover_iff_simple_of_fixes_suffix cut 1 y (fun _ _ => rfl)
  change MonkCover cut 1 y ↔ y =
    (adjacentTransposition (adjacentPositionOfIndex cut)).trans (Equiv.refl (Fin n)) at h
  simpa only [Equiv.trans_refl] using h

/-- In Monk's multiplication formula, every crossing cover has coefficient one. -/
theorem schubertCoefficient_mul_simple {n : ℕ} (cut : Fin (n - 1))
    (x w : Equiv.Perm (Fin n)) :
    schubertCoefficient x (adjacentTransposition (adjacentPositionOfIndex cut)) w =
      if MonkCover cut x w then 1 else 0 := by
  have h := schubertCoefficient_cutConvolution cut x 1 w
  simp only [monkCover_one_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    schubertCoefficient_identity] at h
  rw [h]
  by_cases hc : MonkCover cut x w
  · rw [ite_eq_left hc]
    refine (Finset.sum_eq_single x ?_ ?_).trans ?_
    · intro y _ hy
      rw [ite_eq_right (Ne.symm hy), ite_self]
    · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
    · rw [ite_eq_left hc, ite_eq_left rfl]
  · rw [ite_eq_right hc]
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : x = y
    · subst y
      rw [ite_eq_right hc]
    · rw [ite_eq_right hy, ite_self]

/-- The formula with a simple factor on the left agrees with the same crossing-cover rule. -/
theorem schubertCoefficient_simple_mul {n : ℕ} (cut : Fin (n - 1))
    (x w : Equiv.Perm (Fin n)) :
    schubertCoefficient (adjacentTransposition (adjacentPositionOfIndex cut)) x w =
      if MonkCover cut x w then 1 else 0 :=
  (schubertCoefficient_comm _ _ _).trans (schubertCoefficient_mul_simple cut x w)

private theorem coinvariantDivisor_is_simple {n : ℕ} (cut : Fin (n - 1)) :
    coinvariantDivisor ℤ cut =
      coinvariantSchubertBasis ℤ n (adjacentTransposition (adjacentPositionOfIndex cut)) := by
  have h := coinvariantDivisor_mul_basis (R := ℤ) cut 1
  rw [coinvariantSchubertBasis_one, mul_one] at h
  simpa only [monkCover_one_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h

private theorem coinvariantDivisor_coordinates {n : ℕ} (cut : Fin (n - 1))
    (a : Coinvariant ℤ n) (w : Equiv.Perm (Fin n)) :
    (coinvariantSchubertBasis ℤ n).repr (coinvariantDivisor ℤ cut * a) w =
      ∑ z : Equiv.Perm (Fin n), if MonkCover cut z w then
        (coinvariantSchubertBasis ℤ n).repr a z else 0 := by
  let basis := coinvariantSchubertBasis ℤ n
  change basis.repr (coinvariantDivisor ℤ cut * a) w =
    ∑ z : Equiv.Perm (Fin n), if MonkCover cut z w then basis.repr a z else 0
  conv_lhs => rw [← basis.sum_repr a]
  rw [Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro z _
  rw [mul_smul_comm, map_smul, Finsupp.smul_apply,
    basis_divisor_coordinates basis (coinvariantDivisor ℤ) MonkCover
      (coinvariantDivisor_mul_basis (R := ℤ))]
  split_ifs <;> simp only [smul_eq_mul, mul_one, mul_zero]

private theorem divisorProduct_coordinates {n m : ℕ} (cuts : Fin m → Fin (n - 1))
    (u w : Equiv.Perm (Fin n)) :
    (coinvariantSchubertBasis ℤ n).repr
      (((List.ofFn cuts).map (coinvariantDivisor ℤ)).prod * coinvariantSchubertBasis ℤ n u) w =
        (monkChainCount cuts u w : ℤ) := by
  induction m generalizing w with
  | zero =>
    rw [List.ofFn_zero, List.map_nil, List.prod_nil, one_mul, Module.Basis.repr_self,
      Finsupp.single_apply, monkChainCount_zero]
    by_cases h : u = w
    · subst w
      simp
    · simp [h]
  | succ m ih =>
    let earlier := Fin.init cuts
    let cut := cuts (Fin.last m)
    have hcuts : Fin.snoc earlier cut = cuts :=
      Fin.snoc_init_self (α := fun _ : Fin (m + 1) => Fin (n - 1)) cuts
    rw [← hcuts, List.ofFn_succ_last]
    simp only [Fin.snoc_last, Fin.snoc_castSucc, List.map_append, List.map_singleton,
      List.prod_append, List.prod_singleton]
    rw [mul_comm _ (coinvariantDivisor ℤ cut), mul_assoc,
      coinvariantDivisor_coordinates, monkChainCount_snoc, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [ih earlier z]
    split_ifs <;> simp only [Nat.cast_zero]

/-- The coefficient of a separated simple product is the number of ordered crossing chains. -/
theorem schubertCoefficient_eq_card_monkChain {n m : ℕ}
    (cuts : Fin m → Fin (n - 1)) (hsep : SeparatedMonkCuts cuts) (u w : Equiv.Perm (Fin n)) :
    schubertCoefficient u (simpleCutProduct cuts) w =
      Nat.card {edges : Fin m → Fin n × Fin n // MonkChain cuts u w edges} := by
  have hpair : (List.ofFn cuts).Pairwise (fun a b => a.val + 1 + 1 ≤ b.val) := by
    rw [List.pairwise_ofFn]
    intro i j hij
    have h := hsep i j hij
    omega
  have hproduct := spacedCutProduct (r := 1) (Or.inl rfl) (List.ofFn cuts)
    (fun k _ => Nat.succ_le_succ (Nat.zero_le k.val)) hpair
  have hfactor : (cutFactor 1 : Fin (n - 1) → _) =
      fun k => adjacentTransposition (adjacentPositionOfIndex k) := rfl
  simp only [hfactor, ← coinvariantDivisor_is_simple] at hproduct
  change coinvariantSchubertBasis ℤ n (simpleCutProduct cuts) = _ at hproduct
  apply Int.ofNat_injective
  change (schubertCoefficient u (simpleCutProduct cuts) w : ℤ) = (monkChainCount cuts u w : ℤ)
  rw [schubertCoefficient_eq_structureConst]
  change structureCoefficients ℤ _ _ _ = _
  rw [← coinvariantSchubertBasis_repr_mul, hproduct, mul_comm]
  exact divisorProduct_coordinates cuts u w

/-- Monk's rule in coefficient form, together with the resulting crossing-chain formula. -/
theorem monkRule_spec :
    (∀ n (cut : Fin (n - 1)) (x w : Equiv.Perm (Fin n)),
      schubertCoefficient (adjacentTransposition (adjacentPositionOfIndex cut)) x w =
        if ∃ edge : Fin n × Fin n, edge.1 < edge.2 ∧
          edge.1.val ≤ cut.val ∧ cut.val < edge.2.val ∧
          length (x * Equiv.swap edge.1 edge.2) = length x + 1 ∧
          w = x * Equiv.swap edge.1 edge.2 then 1 else 0) ∧
    ∀ n m (cuts : Fin m → Fin (n - 1)), SeparatedMonkCuts cuts →
      ∀ u w : Equiv.Perm (Fin n),
        schubertCoefficient u (simpleCutProduct cuts) w =
          Nat.card {edges : Fin m → Fin n × Fin n // MonkChain cuts u w edges} := by
  refine ⟨?_, fun _ _ => schubertCoefficient_eq_card_monkChain⟩
  intro n cut x w
  rw [schubertCoefficient_simple_mul]
  simp only [Schubert.FinPermutation.MonkCover, MonkStep, and_assoc]

end SchubertIntersections
