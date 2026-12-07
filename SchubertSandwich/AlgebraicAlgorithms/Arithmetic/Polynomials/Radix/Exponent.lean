import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! # Encode a bounded exponent vector by its low-to-high radix digits -/

namespace PolynomialSystems

variable {n : ℕ}

/-- The address of a monomial in a dense polynomial array. -/
def radixExponent (base : ℕ) (e : Fin n →₀ ℕ) : ℕ := Nat.ofDigits base (List.ofFn e)

private theorem ofDigits_ofFn_eq_sum (base : ℕ) (f : Fin n → ℕ) :
    Nat.ofDigits base (List.ofFn f) = ∑ i, f i * base ^ i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.mul_one, Fin.val_succ, pow_succ']
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ac_rfl

/-- The radix address equals the sum of the exponent digits weighted by their positional powers. -/
theorem radixExponent_eq_sum (base : ℕ) (e : Fin n →₀ ℕ) :
    radixExponent base e = e.sum (fun i k => k * base ^ i.val) := by
  rw [radixExponent, ofDigits_ofFn_eq_sum]
  exact (Finsupp.sum_fintype e (fun i k => k * base ^ i.val) (fun _ => Nat.zero_mul _)).symm

/-- A bounded exponent vector has radix address below the number of addresses for its dimension. -/
theorem radixExponent_lt {base : ℕ} (hb : 1 < base) (e : Fin n →₀ ℕ) (he : ∀ i, e i < base) :
    radixExponent base e < base ^ n := by
  unfold radixExponent
  have h (i : ℕ) (hi : i ∈ List.ofFn e) : i < base := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
    exact he j
  exact (Nat.ofDigits_lt_base_pow_length hb h).trans_eq (by rw [List.length_ofFn])

/-- Two exponent vectors with bounded digits agree when their radix addresses agree. -/
theorem radixExponent_injective {base : ℕ} (hb : 1 < base) {e f : Fin n →₀ ℕ}
    (he : ∀ i, e i < base) (hf : ∀ i, f i < base) (hEq : radixExponent base e = radixExponent
      base f) :
    e = f := by
  have hList : List.ofFn e = List.ofFn f := Nat.ofDigits_inj_of_len_eq hb (by simp)
    (fun x hx => by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; exact he j)
    (fun x hx => by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; exact hf j) hEq
  apply Finsupp.ext
  exact congrFun (List.ofFn_injective hList)

/-- Extracting a digit from a bounded exponent vector's radix address recovers that coordinate. -/
theorem radixExponent_digit {base : ℕ} (hb : 0 < base) (e : Fin n →₀ ℕ)
    (he : ∀ j, e j < base) (i : Fin n) :
    radixExponent base e / base ^ i.val % base = e i := by
  unfold radixExponent
  have hDigits (d : ℕ) (hd : d ∈ List.ofFn e) : d < base := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
    exact he j
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop i.val hb _ hDigits]
  have h : i.val < (List.ofFn (e : Fin n → ℕ)).length := by simpa only [List.length_ofFn]
    using i.isLt
  rw [List.drop_eq_getElem_cons h, List.getElem_ofFn, Nat.ofDigits_cons, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (he i)]

end PolynomialSystems
