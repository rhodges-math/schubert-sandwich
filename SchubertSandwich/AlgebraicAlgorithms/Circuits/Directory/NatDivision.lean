import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.DirectoryNatArithmetic

/-! # Quotient, remainder and subtraction on compact directory fields -/

namespace RelativizedClasses.DirectoryNat

open Complexity Encodings LinearProgramming

private def workWidth (f g : List Bool → ℕ) (x : List Bool) : ℕ :=
  (f x).bits.length + (g x).bits.length + 2

private theorem workWidth_unary {f g : List Bool → ℕ}
    (hf : DirectoryNat f) (hg : DirectoryNat g) : UnaryFn (workWidth f g) :=
  ((UnaryFn.length hf).add (UnaryFn.length hg)).add (UnaryFn.const 2)

private theorem wordFits_left (f g : List Bool → ℕ) (x : List Bool) :
    f x < 2 ^ (workWidth f g x - 1) := by
  have h : f x < 2 ^ (f x).bits.length := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mp le_rfl
  exact h.trans_le (Nat.pow_le_pow_right (by decide) (by unfold workWidth; omega))

private theorem wordFits_right (f g : List Bool → ℕ) (x : List Bool) :
    g x < 2 ^ (workWidth f g x - 1) := by
  have h : g x < 2 ^ (g x).bits.length := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mp le_rfl
  exact h.trans_le (Nat.pow_le_pow_right (by decide) (by unfold workWidth; omega))

private theorem workWidth_input {f g : List Bool → ℕ} (hf : DirectoryNat f) (hg : DirectoryNat g) :
    WordFn (workWidth f g) (fun x => (f x : ℤ)) ∧ WordFn (workWidth f g) (fun x => (g x : ℤ)) := by
  have h := workWidth_unary hf hg
  refine ⟨?_, ?_⟩
  · have hi := binaryValue_wordFn (W := workWidth f g) h hf (fun x => by unfold workWidth; omega)
    simpa only [Nat.fromBitsLE_bits] using hi
  · have hi := binaryValue_wordFn (W := workWidth f g) h hg (fun x => by unfold workWidth; omega)
    simpa only [Nat.fromBitsLE_bits] using hi

/-- Saturating subtraction has polynomial time in the numeral lengths. -/
theorem sub {f g : List Bool → ℕ} (hf : DirectoryNat f) (hg : DirectoryNat g) :
    DirectoryNat (fun x => f x - g x) := by
  obtain ⟨a, b⟩ := workWidth_input hf hg
  have fits (x : List Bool) : Fits (workWidth f g x) ((f x : ℤ) - (g x : ℤ)) := by
    have ha : (f x : ℤ) < (2 : ℤ) ^ (workWidth f g x - 1) := by exact_mod_cast wordFits_left f g x
    have hb : (g x : ℤ) < (2 : ℤ) ^ (workWidth f g x - 1) := by exact_mod_cast wordFits_right f g x
    unfold Fits
    rw [abs_lt]
    omega
  refine mem_FP_of_eq (wordFn_toNat_bits_mem_FP (a.sub b) fits) fun x => ?_
  apply congrArg Nat.bits
  change ((f x : ℤ) - (g x : ℤ)).toNat = f x - g x
  omega

/-- Unsigned quotient uses the checked bitwise quotient program, with the
natural-number convention at denominator zero. -/
theorem div {f g : List Bool → ℕ} (hf : DirectoryNat f) (hg : DirectoryNat g) :
    DirectoryNat (fun x => f x / g x) := by
  obtain ⟨a, b⟩ := workWidth_input hf hg
  let quotient := fun x => udiv (word (workWidth f g x) (f x : ℤ)) (word (workWidth f g x)
    (g x : ℤ))
  have hWord : quotient ∈ FP := udiv_mem_FP a b
  have hPositive : FPPred (fun x => 0 < g x) := (constant 0).lt hg
  refine mem_FP_of_eq (FPPred.ite_mem_FP hPositive (read hWord) (constant 0)) fun x => ?_
  by_cases h : 0 < g x
  · rw [ite_eq_left h]
    apply congrArg Nat.bits
    have enough : ∀ c : ℕ, c < 2 ^ (workWidth f g x - 1) → c < 2 ^ workWidth f g x :=
      fun _ hc => hc.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    change Nat.fromBitsLE (udiv (word (workWidth f g x) (f x : ℤ))
      (word (workWidth f g x) (g x : ℤ))) = _
    rw [word_natCast, word_natCast, udiv_toBitsLE (enough _ (wordFits_left f g x)) h
      (enough _ (wordFits_right f g x)), Nat.fromBitsLE_toBitsLE]
    exact (Nat.div_le_self _ _).trans_lt (enough _ (wordFits_left f g x))
  · rw [ite_eq_right h]
    change (0 : ℕ).bits = (f x / g x).bits
    rw [Nat.eq_zero_of_not_pos h, Nat.div_zero]

/-- Remainder uses the same total quotient and arithmetic closure. -/
theorem mod {f g : List Bool → ℕ} (hf : DirectoryNat f) (hg : DirectoryNat g) :
    DirectoryNat (fun x => f x % g x) :=
  (hf.sub (hg.mul (hf.div hg))).congr fun x => by
    have h := Nat.mod_add_div (f x) (g x)
    omega

end RelativizedClasses.DirectoryNat
