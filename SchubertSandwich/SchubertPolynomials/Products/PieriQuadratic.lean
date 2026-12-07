import SchubertSandwich.SchubertPolynomials.Products.PieriOperators
import SchubertSandwich.Permutations.Statistics.TwoCoverWeights

/-! # Two-step coordinates of the elementary quadratic class

The quadratic initial-sum identity and the signed root matrices give the
truncated root-inner-product weight along each two-step upward path.
-/

namespace SchubertPolynomial

open Schubert.FinPermutation MvPolynomial
open scoped Classical BigOperators

private theorem sum_ite_triple_comm
    {I E F R : Type*} [Fintype I] [Fintype E] [Fintype F] [AddCommMonoid R]
    (Q : I → Prop) [DecidablePred Q] (P : E → F → Prop) [∀ e, DecidablePred (P e)]
    (weight : I → E → F → R) :
    (∑ i, if Q i then ∑ e, ∑ f, if P e f then weight i e f else 0 else 0) =
      ∑ e, ∑ f, if P e f then ∑ i, if Q i then weight i e f else 0 else 0 := by
  have h (i : I) :
      (if Q i then ∑ e, ∑ f, if P e f then weight i e f else 0 else 0) =
        ∑ e, ∑ f, if Q i then (if P e f then weight i e f else 0) else 0 := by
    by_cases hi : Q i
    · simp only [ite_eq_left hi]
    · simp only [ite_eq_right hi, Finset.sum_const_zero]
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hp : P e f
  · simp only [ite_eq_left hp]
  · simp only [ite_eq_right hp, ite_self, Finset.sum_const_zero]

/-- Twice each elementary-column multiplication coordinate is the sum of the
two-step cut-product minus truncated root-inner-product weights. -/
theorem two_mul_coinvariantColumn_coordinates {n : ℕ} (cut : Fin (n - 1))
    (u w : Equiv.Perm (Fin n)) :
    2 * (coinvariantSchubertBasis ℤ n).repr
        (coinvariantColumn ℤ cut * coinvariantSchubertBasis ℤ n u) w =
      ∑ e : Fin n × Fin n, ∑ f : Fin n × Fin n,
        if UpwardSwap u e ∧ UpwardSwap (u * Equiv.swap e.1 e.2) f ∧
            w = (u * Equiv.swap e.1 e.2) * Equiv.swap f.1 f.2 then
          twoCoverWeight cut e f else 0 := by
  let b := coinvariantSchubertBasis ℤ n
  have hsum : b.repr
      ((∑ i : Fin n, if i.val ≤ cut.val then
          (Ideal.Quotient.mk (symmetricIdeal ℤ n) (X i)) ^ 2 else 0) * b u) w =
        ∑ i : Fin n, if i.val ≤ cut.val then
          b.repr ((Ideal.Quotient.mk (symmetricIdeal ℤ n) (X i)) ^ 2 * b u) w else 0 := by
    rw [Finset.sum_mul, map_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val ≤ cut.val
    · rw [ite_eq_left hi, ite_eq_left hi]
    · rw [ite_eq_right hi, zero_mul, map_zero, Finsupp.zero_apply, ite_eq_right hi]
  have hleft : b.repr ((2 * coinvariantColumn ℤ cut) * b u) w =
      2 * b.repr (coinvariantColumn ℤ cut * b u) w := by
    simp only [two_mul, add_mul, map_add, Finsupp.add_apply]
  have hcol := congrArg (fun a : Coinvariant ℤ n => b.repr (a * b u) w)
    (two_mul_coinvariantColumn (R := ℤ) cut)
  rw [hleft, sub_mul, map_sub, Finsupp.sub_apply, hsum] at hcol
  dsimp only [b] at hcol
  rw [coinvariantDivisor_sq_coordinates] at hcol
  simp_rw [coinvariantVariable_sq_coordinates] at hcol
  have hroots := sum_ite_triple_comm
    (fun i : Fin n => i.val ≤ cut.val)
    (fun e f : Fin n × Fin n => UpwardSwap u e ∧
      UpwardSwap (u * Equiv.swap e.1 e.2) f ∧
        w = (u * Equiv.swap e.1 e.2) * Equiv.swap f.1 f.2)
    (fun i e f => rootEntry i e * rootEntry i f)
  rw [hroots] at hcol
  rw [hcol, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hpath : UpwardSwap u e ∧ UpwardSwap (u * Equiv.swap e.1 e.2) f ∧
      w = (u * Equiv.swap e.1 e.2) * Equiv.swap f.1 f.2
  · simp only [ite_eq_left hpath]
    rfl
  · simp only [ite_eq_right hpath, sub_self]

/-- An elementary-column coordinate is one exactly at a two-cover column endpoint. -/
theorem coinvariantColumn_mul_basis_coordinates {n : ℕ} (cut : Fin (n - 1))
    (u w : Equiv.Perm (Fin n)) :
    (coinvariantSchubertBasis ℤ n).repr
        (coinvariantColumn ℤ cut * coinvariantSchubertBasis ℤ n u) w =
      if ColumnPieriStep cut u w then 1 else 0 := by
  have h := two_mul_coinvariantColumn_coordinates cut u w
  rw [twoCoverWeight_sum] at h
  by_cases hstep : ColumnPieriStep cut u w
  · rw [ite_eq_left hstep] at h
    rw [ite_eq_left hstep]
    omega
  · rw [ite_eq_right hstep] at h
    rw [ite_eq_right hstep]
    omega

end SchubertPolynomial
