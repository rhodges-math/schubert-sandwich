import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.EvalFrame
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.FactorBankRouting
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Dense scalar polynomial evaluation over a modular word -/

namespace RelativizedClasses

open scoped Polynomial BigOperators
open Finset

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Each term takes its input coefficient and the point power of the same index. -/
def polynomialEvalFactorGate (q _row term factor bit : ℕ) : AddressedGate :=
  if factor = 0 then .copy ((powerBank q).width + (term * 2 ^ q + bit))
  else if factor = 1 then .copy (term * (powerSchedule q 0 q).width + bit)
  else .constant (decide (bit = 0))

/-- All terms are formed in parallel and then added by a balanced tree. -/
abbrev polynomialEvalSchedule (q : ℕ) : LayerSchedule :=
  wordProductSums (polynomialEvalFrame q) q (wordProductFactorRoute q (polynomialEvalFactorGate q))

private def polynomialEvalFactor {R : Type*} [Semiring R] (p : R[X]) (x : R)
    (term factor : ℕ) : R :=
  if factor = 0 then p.coeff term else if factor = 1 then x ^ term else 1

private theorem polynomialEvalFactor_prod {R : Type*} [CommSemiring R] {term width : ℕ}
    (hw : 2 ≤ width) (p : R[X]) (x : R) :
    (∏ k ∈ range width, polynomialEvalFactor p x term k) = p.coeff term * x ^ term := by
  have h := Finset.prod_subset (f := polynomialEvalFactor p x term) (Finset.range_subset_range.mpr
    hw)
    (fun j _ hj => by
      have hj' : 2 ≤ j := Nat.le_of_not_gt (fun h => hj (mem_range.mpr h))
      simp only [polynomialEvalFactor, ite_eq_right (by omega : j ≠ 0), ite_eq_right
        (by omega : j ≠ 1)])
  rw [← h, show (2 : ℕ) = 1 + 1 from rfl, Finset.prod_range_succ, Finset.prod_range_one]
  rfl

/-- The low word gives the value of a polynomial that fits the coefficient frame. -/
theorem polynomialEvalSchedule_eval {q : ℕ} (hq : 0 < q) (p : (Word q)[X])
    (hp : p.natDegree < 2 ^ q) (x : Word q) (bit : Fin (2 ^ q)) :
    (polynomialEvalSchedule q).contents (polynomialEvalInputs x p) (polynomialEvalSchedule q).depth
      bit.val = modularBit (p.eval x) bit := by
  have hW : 2 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) hq
  have hFactor (_row term factor bit : Fin (2 ^ q)) :
      (polynomialEvalFactorGate q _row.val term.val factor.val bit.val).eval
        ((polynomialEvalFrame q).contents (polynomialEvalInputs x p) (polynomialEvalFrame
          q).depth) =
        modularBit (polynomialEvalFactor p x term.val factor.val) bit := by
    simp only [polynomialEvalFactorGate, polynomialEvalFactor]
    by_cases h₀ : factor.val = 0
    · rw [ite_eq_left h₀, ite_eq_left h₀, AddressedGate.eval, polynomialEvalFrame_coeff]
    · rw [ite_eq_right h₀, ite_eq_right h₀]
      by_cases h₁ : factor.val = 1
      · rw [ite_eq_left h₁, ite_eq_left h₁, AddressedGate.eval, polynomialEvalFrame_power]
      · rw [ite_eq_right h₁, ite_eq_right h₁, AddressedGate.eval, modularBit_one]
  have run := wordProductSums_routedContents (source := polynomialEvalFrame q)
    (factor := polynomialEvalFactorGate q) (input := polynomialEvalInputs x p)
    (values := fun _ term factor => polynomialEvalFactor p x term factor) hFactor 0 bit
  have hRun :
      (polynomialEvalSchedule q).contents (polynomialEvalInputs x p) (polynomialEvalSchedule
        q).depth
        bit.val = modularBit
          (∑ term : Fin (2 ^ q), ∏ k ∈ range (2 ^ q), polynomialEvalFactor p x term.val k) bit := by
    simpa only [Fin.val_zero, zero_mul, zero_add] using run
  refine hRun.trans ?_
  congr 1
  simp only [polynomialEvalFactor_prod hW]
  rw [Fin.sum_univ_eq_sum_range (fun k => p.coeff k * x ^ k)]
  exact (Polynomial.eval_eq_sum_range' hp x).symm

end RelativizedClasses
