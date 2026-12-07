import SchubertSandwich.Paper.ConditionalTableFrameLengths
import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.ReadoutResetBudget

/-! # The serialized table stack has polynomial length -/

namespace Sandwich

open RelativizedClasses

/-- A rank polynomial is bounded by one fixed power of the input scale. -/
theorem tableSpacing_power (b : Polynomial ℕ) :
    ∃ power : ℕ, ∀ {n N : ℕ}, 2 ≤ N → n ≤ N → (b.eval n).size ≤ N ^ power := by
  obtain ⟨coefficient, exponent, _, fit⟩ := registerPolynomial_bound b 1
  refine ⟨exponent + coefficient, fun {n N} hN hn => ?_⟩
  have hex := fit N (by omega) n (by simpa only [Nat.one_mul] using hn)
  have hc : coefficient ≤ N ^ coefficient :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hN _)
  rw [pow_add, Nat.mul_comm]
  exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (hex.trans (Nat.mul_le_mul_right _ hc))

/-- The input copy and frames fit a fixed power of rank plus address width. -/
theorem tableStack_power {n ell advicePower spacingPower endpointPower : ℕ} (hn : 2 ≤ n)
    (desc : List Bool) (r : Fin (2 ^ ell)) (spacing : ℕ)
    (descFit : desc.length ≤ (n + ell) ^ advicePower)
    (spacingFit : spacing.size ≤ (n + ell) ^ spacingPower) :
    let N := n + ell
    let e := max 1 (max advicePower (max spacingPower endpointPower))
    let input := encodeTableBit n desc r
    let width := tableFrameBudget input ell spacing (N ^ endpointPower)
    (input.length + 3) * (2 * width + 4) ≤ N ^ (2 * e + 16) := by
  intro N e input width
  have two : 2 ≤ N := by dsimp only [N]; omega
  have pos : 0 < N := by omega
  have one : 1 ≤ N ^ e := Nat.one_le_pow _ _ pos
  have scale : N ≤ N ^ e := by
    simpa only [pow_one] using Nat.pow_le_pow_right pos (le_max_left 1 _)
  have descFit' : desc.length ≤ N ^ e := descFit.trans (Nat.pow_le_pow_right pos
    ((le_max_left advicePower _).trans (le_max_right 1 _)))
  have spacingFit' : spacing.size ≤ N ^ e := spacingFit.trans (Nat.pow_le_pow_right pos
    ((le_max_left spacingPower _).trans ((le_max_right advicePower _).trans (le_max_right 1 _))))
  have endpointFit : N ^ endpointPower ≤ N ^ e := Nat.pow_le_pow_right pos
    ((le_max_right spacingPower endpointPower).trans
      ((le_max_right advicePower _).trans (le_max_right 1 _)))
  have raw : input.length ≤ 8 * N ^ e := by
    change (encodeTableBit n desc r).length ≤ _
    rw [encodeTableBit_lengths]
    change n + ell ≤ _ at scale
    omega
  have charge : width ≤ 2600 * N ^ e := by
    unfold width tableFrameBudget
    have ellFit : ell ≤ N ^ e := (Nat.le_add_left _ _).trans scale
    omega
  have limit : 57244 ≤ N ^ 16 :=
    (by decide : 57244 ≤ 2 ^ 16).trans (Nat.pow_le_pow_left two 16)
  calc
    _ ≤ (11 * N ^ e) * (5204 * N ^ e) := Nat.mul_le_mul (by omega) (by omega)
    _ = 57244 * N ^ (2 * e) := by rw [Nat.mul_comm 2 e, pow_mul, pow_two]; ring
    _ ≤ _ := by rw [pow_add, Nat.mul_comm 57244]; exact Nat.mul_le_mul_left _ limit

end Sandwich
