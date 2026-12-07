import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.GcdScheduleCorrect
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.BitRoundAt
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.BankDirectory

/-! # Level invariants for the parallel integer common-factor reduction -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The tagged nodes use the same two addresses as the balanced-product rewire. -/
noncomputable def integerGcdBankValue (size : ℕ) {t : ℕ} (values : Fin (2 ^ t) → ℤ[X]) :
    ℕ → Fin (2 ^ t) → ℤ[X]
  | 0, i => values i
  | level + 1, i =>
    integerGcdPair (integerGcdBankValue size values level (productLeftBlock i))
      (integerGcdBankValue size values level (productRightBlock i)) size

/-- Each reachable frame contains a nonzero polynomial of bounded degree and coefficient size. -/
theorem integerGcdBankValue_bounds {t degree size width : ℕ} (values : Fin (2 ^ t) → ℤ[X])
    (hs : degree + degree ≤ size) (hn : ∀ j, values j ≠ 0)
    (hd : ∀ j, (values j).natDegree ≤ degree) (hb : ∀ j k, |(values j).coeff k| ≤ (2 : ℤ) ^ width)
    (r : ℕ) (i : Fin (2 ^ t)) :
    let P := integerGcdBankValue size values r i
    P ≠ 0 ∧ P.natDegree ≤ degree ∧
      ∀ k, |P.coeff k| ≤ (2 : ℤ) ^ gcdTreeRegisterBits size width r := by
  dsimp only
  induction r generalizing i with
  | zero =>
    refine ⟨hn i, hd i, fun k => (hb i k).trans (pow_le_pow_right₀ (by decide) ?_)⟩
    simp only [gcdTreeRegisterBits, pow_zero, one_mul]
    omega
  | succ r ih =>
    let p := integerGcdBankValue size values r (productLeftBlock i)
    let q := integerGcdBankValue size values r (productRightBlock i)
    obtain ⟨hp, hdp, hbp⟩ := ih (productLeftBlock i)
    obtain ⟨hq, hdq, hbq⟩ := ih (productRightBlock i)
    have hdeg : p.natDegree + q.natDegree ≤ size := (Nat.add_le_add hdp hdq).trans hs
    have hstep : gcdTreeRegisterBits size width r ≤ gcdTreeRegisterBits size width (r + 1) := by
      simp only [gcdTreeRegisterBits, pow_succ']
      rw [Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by omega)
    have hnz : integerGcdPair p q size ≠ 0 := by
      rw [integerGcdPair, ite_eq_right hp]
      exact (integerGcdCandidate_spec hp hdeg).1
    refine ⟨hnz, (integerGcdPair_degree_le p q hdeg).trans (max_le hdp hdq), fun k => ?_⟩
    change |(integerGcdPair p q size).coeff k| ≤ _
    rw [integerGcdPair, ite_eq_right hp]
    unfold integerGcdCandidate
    split
    · exact (hbp k).trans (pow_le_pow_right₀ (by decide) hstep)
    · exact (integerRemainderNumerator_bound _ size _ k hdeg hbp hbq).trans
        (pow_le_pow_right₀ (by decide) (remainderBits_le_nextGcdTreeBits size width r))

/-- Every active branch agrees with the ordinary balanced common-factor tree. -/
theorem integerGcdBankValue_eq_tree {t size : ℕ} (values : ℕ → ℤ[X]) (r : ℕ)
    (i : Fin (2 ^ t)) (h : (i.val + 1) * 2 ^ r ≤ 2 ^ t) :
    integerGcdBankValue size (fun i : Fin (2 ^ t) => values i.val) r i =
      integerGcdTree size values r i.val := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    have hb : (2 * i.val + 2) * 2 ^ r ≤ 2 ^ t := by
      convert h using 1
      rw [pow_succ]
      ring
    have hn : 2 * i.val + 2 ≤ 2 ^ t :=
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos r)).trans hb
    have hl : (productLeftBlock i).val = 2 * i.val := Nat.mod_eq_of_lt (by omega)
    have hr : (productRightBlock i).val = 2 * i.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hs : ((productLeftBlock i).val + 1) * 2 ^ r ≤ 2 ^ t := by
      rw [hl]
      exact (Nat.mul_le_mul_right _ (by omega : 2 * i.val + 1 ≤ 2 * i.val + 2)).trans hb
    have ht : ((productRightBlock i).val + 1) * 2 ^ r ≤ 2 ^ t := by rwa [hr]
    rw [integerGcdBankValue, integerGcdTree, ih (productLeftBlock i) hs, ih (productRightBlock
      i) ht, hl, hr]

end RelativizedClasses
