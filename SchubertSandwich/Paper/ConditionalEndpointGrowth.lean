import SchubertSandwich.Paper.ConditionalEndpointInputFields
import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.ReadoutResetBudget

/-! # Collect the polynomial bounds in rank and binary table length -/

namespace Sandwich

open Complexity Encodings RelativizedClasses

/-- Natural polynomial bounds on compact packets can be absorbed into a single fixed power. -/
theorem endpointUnary_powerBound {f : List Bool → ℕ} (hf : UnaryFn f) :
    ∃ power : ℕ, ∀ N ≥ 2, ∀ x : List Bool, x.length ≤ 150 * N ^ 4 → f x ≤ N ^ power := by
  obtain ⟨cost, fit⟩ := unaryFn_polynomial_bound hf
  obtain ⟨coefficient, exponent, _, grow⟩ := registerPolynomial_bound cost 150
  refine ⟨4 * exponent + coefficient, fun N hN x hx => ?_⟩
  have exactFit := (fit x).trans (grow (N ^ 4) (Nat.one_le_pow _ _ (by omega)) x.length hx)
  rw [← pow_mul] at exactFit
  have coef : coefficient ≤ N ^ coefficient :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hN _)
  rw [pow_add, Nat.mul_comm]
  exact exactFit.trans (Nat.mul_le_mul_right _ coef)

/-- Five times the sum of rank and address width bounds the startup header. -/
theorem endpointBootHeaderLength {n ell : ℕ} (hn : 2 ≤ n) :
    (pair (unaryList n) (pair ((2 : ℕ) ^ ell).bits [])).length ≤ 5 * (n + ell) := by
  simp only [pair_length, unaryList, List.length_replicate, Nat.size_eq_bits_len,
    Nat.size_pow, List.length_nil]
  omega

/-- Both the initial compact packet and every later encoded stack have the same polynomial bound. -/
theorem endpointPackedGrowth {n ell framePower digitPower indexPower : ℕ} (hn : 2 ≤ n) :
    let N := n + ell
    let power := max 4 (max framePower (max digitPower indexPower))
    ∀ rawLen width : ℕ,
    rawLen ≤ 100 * N ^ 4 + 4 * N ^ indexPower + N ^ digitPower →
    width ≤ N ^ framePower →
    max (rawLen + 2) (2 * (4 * (2 * width + 2) + 2)) ≤ N ^ (power + 8) := by
  intro N power rawLen width rawBound widthBound
  have two : 2 ≤ N := by dsimp [N]; omega
  have pos : 0 < N := by omega
  have h₁ : N ^ 4 ≤ N ^ power := Nat.pow_le_pow_right pos (le_max_left _ _)
  have h₂ : N ^ framePower ≤ N ^ power :=
    Nat.pow_le_pow_right pos ((le_max_left _ _).trans (le_max_right _ _))
  have h₃ : N ^ digitPower ≤ N ^ power := Nat.pow_le_pow_right pos
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have h₄ : N ^ indexPower ≤ N ^ power := Nat.pow_le_pow_right pos
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have one := Nat.one_le_pow power N pos
  have pad : 256 ≤ N ^ 8 := Nat.pow_le_pow_left two 8
  rw [pow_add]
  apply le_trans _ (Nat.mul_le_mul_left _ pad)
  rw [Nat.mul_comm]
  exact max_le (by omega) (by omega)

end Sandwich
