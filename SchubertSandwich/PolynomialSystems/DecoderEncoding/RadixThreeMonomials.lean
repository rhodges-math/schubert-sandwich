import SchubertSandwich.PolynomialSystems.DecoderEncoding.DenseMonomialZero
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Digits.Lemmas

/-! # Short radix-three addresses of the monomials used by arithmetic gates -/

namespace PolynomialSystems

open scoped BigOperators

private theorem ternaryDigits_getElem (xs : List ℕ) (small : ∀ x ∈ xs, x < 3) :
    ∀ (i : ℕ) (hi : i < xs.length), Nat.ofDigits 3 xs / 3 ^ i % 3 = xs[i] := by
  induction xs with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [Nat.ofDigits_cons, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        List.getElem_cons_zero]
      exact Nat.mod_eq_of_lt (small x List.mem_cons_self)
    | succ i =>
      rw [pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, Nat.ofDigits_cons,
        Nat.add_mul_div_left _ _ (by decide : 0 < 3),
        Nat.div_eq_of_lt (small x List.mem_cons_self), Nat.zero_add, List.getElem_cons_succ]
      exact ih (fun a ha => small a (List.mem_cons_of_mem _ ha)) i (Nat.lt_of_succ_lt_succ hi)

private theorem ternaryDigits_injective {a b k : ℕ} (ha : a < 3 ^ k) (hb : b < 3 ^ k)
    (eq : ∀ i < k, a / 3 ^ i % 3 = b / 3 ^ i % 3) : a = b := by
  induction k generalizing a b with
  | zero => simp only [pow_zero] at ha hb; omega
  | succ k ih =>
    have hlt (v : ℕ) (h : v < 3 ^ (k + 1)) : v / 3 < 3 ^ k :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr (by simpa only [pow_succ] using h)
    have hquo := ih (hlt a ha) (hlt b hb) (fun i hi => by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm 3, ← pow_succ]
      exact eq (i + 1) (Nat.succ_lt_succ hi))
    have hrem := eq 0 (Nat.zero_lt_succ k)
    simp only [pow_zero, Nat.div_one] at hrem
    rw [← Nat.mod_add_div a 3, ← Nat.mod_add_div b 3, hquo, hrem]

/-- The ternary address is the scalar sum of the exponent digits times successive powers. -/
def ternaryMonomialIndex {k : ℕ} (e : Fin k →₀ ℕ) : ℕ :=
  Nat.ofDigits 3 (List.ofFn fun j => e j)

/-- The address is the place-value sum of the exponent digits. -/
theorem ternaryMonomialIndex_eq_sum {k : ℕ} (e : Fin k →₀ ℕ) :
    ternaryMonomialIndex e = ∑ j : Fin k, e j * 3 ^ j.val := by
  rw [ternaryMonomialIndex, Nat.ofDigits_eq_sum_mapIdx, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j _ _
    simp only [List.getElem_mapIdx, List.getElem_ofFn]

/-- With digit widths in range, the dense literal index and the exponent vector determine each
other. -/
theorem qeDenseMonomial_eq_iff {k index : ℕ} (fit : index < 3 ^ k)
    (e : Fin k →₀ ℕ) (small : ∀ j, e j < 3) :
    (PolynomialSystems.denseMonomial) k 3 index = e ↔ index = ternaryMonomialIndex e := by
  let digits := List.ofFn fun j : Fin k => e j
  have hsmall : ∀ x ∈ digits, x < 3 := by
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact small j
  have hfit : ternaryMonomialIndex e < 3 ^ k := by
    have h := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 3) hsmall
    simpa only [ternaryMonomialIndex, digits, List.length_ofFn] using h
  have hread (j : Fin k) : ternaryMonomialIndex e / 3 ^ j.val % 3 = e j := by
    have hj : j.val < digits.length := by simpa only [digits, List.length_ofFn] using j.isLt
    simpa only [ternaryMonomialIndex, digits, List.getElem_ofFn] using ternaryDigits_getElem
      digits hsmall j.val hj
  constructor
  · intro h
    apply ternaryDigits_injective fit hfit
    intro j hj
    rw [hread ⟨j, hj⟩]
    exact congrArg (fun exponent : Fin k →₀ ℕ => exponent ⟨j, hj⟩) h
  · rintro rfl
    ext j
    exact hread j

/-- Linear monomials name one power of the base. -/
theorem ternaryMonomialIndex_linear {k : ℕ} (j : Fin k) :
    ternaryMonomialIndex (Finsupp.single j 1) = 3 ^ j.val := by
  rw [ternaryMonomialIndex_eq_sum, Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Finsupp.single_eq_of_ne hi]
  · simp

/-- Repeated input wires are allowed. Their two unit exponents add without a carry. -/
theorem ternaryMonomialIndex_quadratic {k : ℕ} (i j : Fin k) :
    ternaryMonomialIndex (Finsupp.single i 1 + Finsupp.single j 1) = 3 ^ i.val + 3 ^ j.val := by
  rw [ternaryMonomialIndex_eq_sum]
  simp only [Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
  rw [← ternaryMonomialIndex_eq_sum, ← ternaryMonomialIndex_eq_sum,
    ternaryMonomialIndex_linear, ternaryMonomialIndex_linear]

end PolynomialSystems
