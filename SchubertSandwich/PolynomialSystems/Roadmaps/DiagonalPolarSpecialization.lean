import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp

/-! # Counting the diagonal specialization of the sampling polar system -/

namespace PolynomialSystems

open Finset Polynomial

private theorem exists_root_enumeration {F : Type*} [Field F] [IsAlgClosed F]
    (p : Polynomial F) (hsep : p.Separable) {m : ℕ} (hm : p.natDegree = m) :
    ∃ r : Fin m → F, Function.Injective r ∧ ∀ i, p.IsRoot (r i) := by
  classical
  let s := p.roots.toFinset
  have hsplit : p.Splits := IsAlgClosed.splits _
  have hn := (nodup_roots_iff_of_splits hsep.ne_zero hsplit).mpr hsep
  have hc : Fintype.card s = m := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hn, hsplit.natDegree_eq_card_roots.symm,
      hm]
  let e : Fin m ≃ s := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun i =>
    (mem_roots hsep.ne_zero).mp
    (Multiset.mem_toFinset.mp (e i).property)⟩

private noncomputable def diagonalTailPolynomial {F : Type*} [Field F] (a b : F) (d : ℕ) :
    Polynomial F :=
  X * (X ^ (d - 2) - C (-(2 * b) / (a * (d : F))))

private theorem diagonalTailPolynomial_spec {F : Type*} [Field F] [CharZero F]
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) {d : ℕ} (hd : 2 < d) :
    (diagonalTailPolynomial a b d).Separable ∧ (diagonalTailPolynomial a b d).natDegree = d - 1 ∧
      ∀ x, (diagonalTailPolynomial a b d).IsRoot x →
        (a * (d : F)) * x ^ (d - 1) + (2 * b) * x = 0 := by
  let c := -(2 * b) / (a * (d : F))
  let n := d - 2
  let q : Polynomial F := X ^ n - C c
  have hn : 0 < n := by omega
  have hdF : (d : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hb))
    (mul_ne_zero ha hdF)
  have hq : q.Separable := separable_X_pow_sub_C c (Nat.cast_ne_zero.mpr hn.ne') hc
  have hcop : IsCoprime (X : Polynomial F) q := by
    refine ⟨C c⁻¹ * X ^ (n - 1), -C c⁻¹, ?_⟩
    change C c⁻¹ * X ^ (n - 1) * X + -C c⁻¹ * (X ^ n - C c) = 1
    rw [mul_assoc, ← pow_succ, Nat.sub_one_add_one_eq_of_pos hn]
    ring_nf
    rw [← C_mul, inv_mul_cancel₀ hc, C_1]
  have hsep : (X * q).Separable := separable_X.mul hq hcop
  refine ⟨hsep, ?_, fun x hx => ?_⟩
  · change (X * q).natDegree = d - 1
    rw [natDegree_mul X_ne_zero hq.ne_zero, natDegree_X]
    have hdeg : q.natDegree = n := by
      unfold q
      rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hn), natDegree_X_pow]
    rw [hdeg]
    omega
  · change (X * q).IsRoot x at hx
    have hx' : x * (x ^ n - c) = 0 := by simpa [Polynomial.IsRoot, q] using hx
    have hc' : (a * (d : F)) * c = -(2 * b) := by
      dsimp only [c]
      field_simp [ha, hdF]
    have hpow : x ^ (d - 1) = x ^ n * x := by rw [← pow_succ, show n + 1 = d - 1 by omega]
    calc
      _ = (a * (d : F)) * (x * (x ^ n - c)) := by rw [hpow]; linear_combination x * hc'
      _ = 0 := by rw [hx', mul_zero]

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {k : ℕ}

end PolynomialSystems
