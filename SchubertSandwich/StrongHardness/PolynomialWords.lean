import SchubertSandwich.StrongHardness.PolynomialClocks
import SchubertSandwich.StrongHardness.UnaryPrinterTotal
import SchubertSandwich.RelativizedClasses.CompositionExactTime
import SchubertSandwich.RelativizedClasses.Lengths
import Complexitylib.Classes.P.NormalForm

/-! # The polynomial-time case of strong hardness

Strong hardness applies to every polynomial clock `(n + 1) ^ K` with identity output length.
The two exponents of the hypothesis do not depend on `K`. A word family printed under such a
clock is polynomial-time computable after any unary reindexing with a unary clock bound.
-/

namespace StrongHardness

open Complexity

/-- Strong hardness gives, for every positive degree `K`, identity-length words printed under the
clock `(n + 1) ^ K` that no SAT-oracle printer with the hypothesis's shorter time and advice
bounds prints at all large lengths. The exponents are independent of `K`. -/
theorem StrongHardnessNP.polynomialWords (h : StrongHardnessNP) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ K : ℕ, 0 < K →
      ∃ word : ℕ → List Bool, (∀ n, (word n).length = n) ∧
        UnaryPrinter word (fun n => (n + 1) ^ K) ∧
        HardForSATPrinters p q (fun n => (n + 1) ^ K) id word := by
  obtain ⟨p, q, hp, hq, hword⟩ := h
  exact ⟨p, q, hp, hq, fun _ hK => hword _ id (polynomialIdentity_hardnessBounds hK)⟩

/-- A unary printer is polynomial-time on reindexed arguments with a unary clock bound. -/
theorem UnaryPrinter.reindex_mem_FP {word : ℕ → List Bool} {clock : ℕ → ℕ}
    (hprint : UnaryPrinter word clock) {N : List Bool → ℕ}
    (hN : UnaryFn N) (hclock : UnaryFn fun z => clock (N z)) :
    (fun z => word (N z)) ∈ FP := by
  obtain ⟨_, first, p, hfirst⟩ := mem_FP_iff_computesInTime_polynomial.mp hN.mem_FP
  obtain ⟨_, last, constant, _, hlast⟩ := hprint.exists_total
  obtain ⟨q, hq⟩ := RelativizedClasses.unaryFn_polynomial_bound hclock
  let budget := Polynomial.C 4 * p + Polynomial.C 11 +
    Polynomial.C constant * (q + Polynomial.C 1)
  have htime : ∀ x : List Bool,
      4 * p.eval x.length + 11 + constant * (clock (List.replicate (N x) true).length + 1) ≤
        budget.eval x.length := by
    intro x
    simp only [budget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      List.length_replicate]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hq x) 1)) _
  have hrun := RelativizedClasses.composition_computesInTime_of_length
    (combined := budget.eval) hfirst hlast htime
  refine mem_FP_iff_computesInTime_polynomial.mpr ⟨_, TM.compositionTM first last, budget, ?_⟩
  simpa only [Function.comp_def, List.length_replicate] using hrun

end StrongHardness
