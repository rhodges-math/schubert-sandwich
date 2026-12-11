import SchubertSandwich.StrongHardness.GeneratorSpec
import SchubertSandwich.RelativizedClasses.TimedOracleQuery
import Complexitylib.SAT.CookLevin.Assembly
import Complexitylib.Classes.P.NormalForm

/-! # Uniform polynomial-clock tests for NP languages

A polynomial many-one reduction to SAT is evaluated by an ordinary machine.
One call to SAT then determines the test's output.
-/

noncomputable section

namespace StrongHardness

open Complexity RelativizedClasses
open scoped Classical

private theorem polynomial_eval_le (p : Polynomial ℕ) (n : ℕ) :
    p.eval n ≤ p.eval 1 * (n + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range n, Polynomial.eval_eq_sum_range 1]
  simp only [one_pow, mul_one, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hid : i ≤ p.natDegree := by
    simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
  exact Nat.mul_le_mul_left _ <| (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
    (Nat.pow_le_pow_right (Nat.succ_pos n) hid)

/-- A one-bit output within a clock characterizes acceptance by the deterministic test. -/
theorem OracleTest.accepts_iff_of_printsWithin (D : OracleTest) (oracle : Language)
    {input advice : List Bool} {bit : Bool} {bound : ℕ}
    (h : D.machine.PrintsWithin oracle input advice [bit] bound) :
    D.Accepts oracle input advice ↔ bit = true := by
  constructor
  · rintro ⟨time, htime⟩
    have hsingle := D.machine.printsWithin_unique oracle h ⟨time, le_rfl, htime⟩
    exact List.cons.inj hsingle |>.1
  · rintro rfl
    obtain ⟨time, _, htime⟩ := h
    exact ⟨time, htime⟩

/-- Each uniform NP language has a fixed polynomial-clock SAT-oracle test with no advice. -/
theorem exists_uniformNPTest {L : Language} (hL : L ∈ NP) :
    ∃ (degree : ℕ) (D : OracleTest),
      D.DecidesInTime SAT.language (fun n => (n + 1) ^ degree) 0 ∧
      ∀ x, D.Accepts SAT.language x [] ↔ x ∈ L := by
  obtain ⟨reduce, hreduce, hcorrect⟩ := SAT.NPComplete_language.2 L hL
  obtain ⟨k, M, p, hcompute⟩ := mem_FP_iff_computesInTime_polynomial.mp hreduce
  let D : OracleTest := ⟨0 + k, queryThenAnswer M⟩
  have hprints (x : List Bool) : D.machine.PrintsWithin SAT.language x []
      [decide (reduce x ∈ SAT.language)] (p.eval x.length + 3) := by
    apply queryThenAnswer_printsWithin
    obtain ⟨c, t, ht, hrun, hhalt, hout⟩ := hcompute x
    exact ⟨c, t, ht, hrun, hhalt, hout⟩
  refine ⟨p.natDegree, D, ?_, fun x => ?_⟩
  · refine ⟨p.eval 1 + 3, by omega, ?_⟩
    intro x advice hadv
    have hnil : advice = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hadv)
    subst advice
    refine ⟨decide (reduce x ∈ SAT.language), ?_⟩
    obtain ⟨t, ht, h⟩ := hprints x
    refine ⟨t, ht.trans ?_, h⟩
    change p.eval x.length + 3 ≤ (p.eval 1 + 3) * ((x.length + 1) ^ p.natDegree + 1)
    have hbound := polynomial_eval_le p x.length
    rw [Nat.add_mul, Nat.mul_add]
    omega
  rw [D.accepts_iff_of_printsWithin SAT.language (hprints x), decide_eq_true_eq]
  exact (hcorrect x).symm

end StrongHardness
