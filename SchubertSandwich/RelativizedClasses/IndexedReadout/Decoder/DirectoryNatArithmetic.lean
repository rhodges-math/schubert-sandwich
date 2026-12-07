import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.ReadoutResetBudget
import SchubertSandwich.LinearProgramming.Words.Quotient
import SchubertSandwich.Encodings.NaturalBinaryOutput

/-! # Polynomial-time directory arithmetic in compact binary -/

namespace RelativizedClasses

open Complexity Encodings LinearProgramming

/-- The natural-valued part of a compact directory description. -/
def DirectoryNat (f : List Bool → ℕ) : Prop :=
  (fun word => (f word).bits) ∈ FP

namespace DirectoryNat

/-- Read a binary field, discarding any redundant high zeros. -/
theorem read {bits : List Bool → List Bool} (h : bits ∈ FP) :
    DirectoryNat (fun word => Nat.fromBitsLE (bits word)) := by
  simpa only [DirectoryNat, LinearProgramming.binValLE_eq_fromBitsLE] using
    binaryValue_bits_mem_FP h

/-- Write a fixed parameter. -/
theorem constant (n : ℕ) : DirectoryNat (fun _ => n) := constFn_mem_FP n.bits

/-- Replace the mathematical view of a directory value pointwise. -/
theorem congr {f g : List Bool → ℕ} (h : DirectoryNat f) (he : ∀ x, f x = g x) :
    DirectoryNat g :=
  mem_FP_of_eq h fun x => congrArg Nat.bits (he x)

/-- Addition preserves polynomial-time binary output. -/
theorem add {f g : List Bool → ℕ} (hf : DirectoryNat f) (hg : DirectoryNat g) :
    DirectoryNat (fun x => f x + g x) := by
  simpa only [DirectoryNat, Nat.fromBitsLE_bits] using binaryAddressAdd_mem_FP hf hg

/-- Multiplication preserves polynomial-time binary output. -/
theorem mul {f g : List Bool → ℕ} (hf : DirectoryNat f) (hg : DirectoryNat g) :
    DirectoryNat (fun x => f x * g x) := by
  simpa only [DirectoryNat, Nat.fromBitsLE_bits] using binaryAddressMul_mem_FP hf hg

/-- A fixed natural power preserves polynomial-time binary output. -/
theorem pow {f : List Bool → ℕ} (hf : DirectoryNat f) (exponent : ℕ) :
    DirectoryNat (fun x => f x ^ exponent) := by
  simpa only [DirectoryNat, Nat.fromBitsLE_bits] using binaryAddressPow_mem_FP hf exponent

/-- Strict comparison of the two binary outputs takes polynomial time. -/
theorem lt {f g : List Bool → ℕ} (hf : DirectoryNat f) (hg : DirectoryNat g) :
    FPPred (fun x => f x < g x) := by
  simpa only [Nat.fromBitsLE_bits] using binaryAddressLt_fpPred hf hg

/-- Non-strict comparison of the two binary outputs takes polynomial time. -/
theorem le {f g : List Bool → ℕ} (hf : DirectoryNat f) (hg : DirectoryNat g) :
    FPPred (fun x => f x ≤ g x) := (hg.lt hf).not.of_iff (fun _ => not_lt)

/-- Equality of the two binary outputs takes polynomial time. -/
theorem eq {f g : List Bool → ℕ} (hf : DirectoryNat f) (hg : DirectoryNat g) :
    FPPred (fun x => f x = g x) :=
  ((hf.le hg).and (hg.le hf)).of_iff (fun _ => ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le,
    h.ge⟩⟩)

/-- A polynomial-time test selects one of two natural output functions. -/
theorem branch {f g : List Bool → ℕ} {p : List Bool → Prop} [DecidablePred p]
    (hp : FPPred p) (hf : DirectoryNat f) (hg : DirectoryNat g) :
    DirectoryNat (fun x => if p x then f x else g x) := by
  refine mem_FP_of_eq (FPPred.ite_mem_FP hp hf hg) fun x => ?_
  by_cases h : p x <;> simp only [h, ite_true, ite_false]

/-- Comparison gives the smaller natural output in polynomial time. -/
theorem min {f g : List Bool → ℕ} (hf : DirectoryNat f) (hg : DirectoryNat g) :
    DirectoryNat (fun x => min (f x) (g x)) :=
  (branch (hf.le hg) hf hg).congr fun x => by
    by_cases h : f x ≤ g x
    · rw [ite_eq_left h, min_eq_left h]
    · rw [ite_eq_right h, min_eq_right (le_of_not_ge h)]

/-- Comparison gives the larger natural output in polynomial time. -/
theorem max {f g : List Bool → ℕ} (hf : DirectoryNat f) (hg : DirectoryNat g) :
    DirectoryNat (fun x => max (f x) (g x)) :=
  (branch (hf.le hg) hg hf).congr fun x => by
    by_cases h : f x ≤ g x
    · rw [ite_eq_left h, max_eq_right h]
    · rw [ite_eq_right h, max_eq_left (le_of_not_ge h)]

/-- The binary output length itself has a unary polynomial-time encoding. -/
theorem size_unary {f : List Bool → ℕ} (hf : DirectoryNat f) :
    UnaryFn (fun x => (f x).size) :=
  (UnaryFn.length hf).of_eq (fun _ => by rw [Nat.size_eq_bits_len])

/-- Convert a short unary quantity to its significant binary digits. -/
theorem ofUnary {f : List Bool → ℕ} (hf : UnaryFn f) : DirectoryNat f := by
  let width := fun x => f x + 2
  have hw := hf.add (UnaryFn.const 2)
  have hfit (x : List Bool) : Fits (width x) (f x : ℤ) := by
    have h := (Nat.lt_two_pow_self (n := f x)).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show f x ≤ width x - 1 by dsimp [width]; omega))
    unfold Fits
    rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ f x)]
    exact_mod_cast h
  refine mem_FP_of_eq (wordFn_toNat_bits_mem_FP (WordFn.ofNat hw hf) hfit) fun x => ?_
  simp only [Int.toNat_natCast]

/-- Computing a power of two is polynomial time when its exponent is available
as a short unary field. -/
theorem twoPow {f : List Bool → ℕ} (hf : UnaryFn f) :
    DirectoryNat (fun x => 2 ^ f x) := by
  have h := Cobham.appendFn_mem_FP (hf.replicate_mem_FP false) (constFn_mem_FP [true])
  exact (read h).congr fun x => by
    induction f x with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, Nat.fromBitsLE_cons, Bool.false_eq_true,
        ite_false, Nat.zero_add, ih, pow_succ]
      omega

/-- Significant size is also available in compact binary. -/
theorem size {f : List Bool → ℕ} (hf : DirectoryNat f) :
    DirectoryNat (fun x => (f x).size) := ofUnary hf.size_unary

/-- A computable preprocessing of a packet preserves a compact value calculation. -/
theorem comp {f : List Bool → ℕ} {g : List Bool → List Bool}
    (hf : DirectoryNat f) (hg : g ∈ FP) : DirectoryNat (fun x => f (g x)) :=
  mem_FP_comp hg hf

end DirectoryNat

end RelativizedClasses
