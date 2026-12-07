import SchubertSandwich.Paper.ConditionalDecoder.ChartTangentRowSpec
import SchubertSandwich.Paper.ConditionalDecoder.ChartTangentRun

/-! # Polynomial pointer and arithmetic bounds for every derivative prefix -/

noncomputable section

namespace Sandwich.TangentSweep

open Complexity Encodings

/-- Keeping the directions of one gate adds eight times the free dimension at most. -/
theorem stepOrdered_size_le {ι : Type*} [DecidableEq ι] {p : TargetRationalProgram ι} {k count : ℕ}
    (s : TangentSweep p k) (h : k < p.size) (order : ι ≃ Fin count) :
    (s.stepOrdered h order).program.size ≤ s.program.size + 8 * count := by
  change (s.program.extend (s.orderedExpression h order)).size ≤ _
  rw [TargetRationalProgram.extend_size]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _j : Fin count, 8 := Finset.sum_le_sum (fun j _ => s.orderedExpression_cost h order j)
    _ = _ := by simp [Nat.mul_comm]

/-- A complete derivative prefix uses only a constant number of gates per coordinate and row. -/
theorem buildOrdered_size_le {ι : Type*} [DecidableEq ι] {p : TargetRationalProgram ι} {count : ℕ}
    (lits : RationalProgramLiterals p) (order : ι ≃ Fin count) (k : ℕ) (h : k ≤ p.size) :
    (buildOrdered lits order k h).sweep.program.size ≤ p.size + 8 * count * k := by
  induction k with
  | zero => simp [buildOrdered, withLiteralsStart]
  | succ k ih =>
    let s := (buildOrdered lits order k (Nat.le_of_succ_le h)).sweep
    change (s.stepOrdered h order).program.size ≤ _
    have hs := stepOrdered_size_le s h order
    have hrec := ih (Nat.le_of_succ_le h)
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact hs.trans (Nat.add_le_add_right hrec _)

/-- Every row has the given free count and uses bounded wire numbers. -/
theorem chartDerivativeRows_length_le {ι : Type*} {count g k : ℕ} (order : ι ≃ Fin count)
    (rows : Fin k → ι → ι ⊕ Fin g) (width : ℕ)
    (hcount : count.size ≤ width) (hg : g.size ≤ width) :
    (chartDerivativeRows order rows).length ≤
      (2 * ((2 * width + 6) * count + 2) + 4) * k + 2 := by
  let row i := bitstringListCode (List.ofFn fun j =>
    indexedChartWire (fun a => (order a).val) (rows i (order.symm j)))
  have hrow (i : Fin k) : (row i).length ≤ (2 * width + 6) * count + 2 := by
    let ws := List.ofFn fun j => indexedChartWire (fun a => (order a).val) (rows i (order.symm j))
    have hwidth (w : List Bool) (hw : w ∈ ws) : w.length ≤ width + 1 := by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
      cases rows i (order.symm j) with
      | inl a =>
        simp only [indexedChartWire, List.length_cons]
        simpa only [Nat.size_eq_bits_len] using Nat.add_le_add_right ((Nat.size_le_size
          (order a).isLt.le).trans hcount) 1
      | inr a =>
        simp only [indexedChartWire, List.length_cons]
        simpa only [Nat.size_eq_bits_len] using Nat.add_le_add_right ((Nat.size_le_size
          a.isLt.le).trans hg) 1
    have hr := bitstringListCode_length_le ws (width + 1) hwidth
    change (bitstringListCode ws).length ≤ _
    simp only [ws, List.length_ofFn] at hr
    exact hr.trans_eq (by ring)
  unfold chartDerivativeRows
  have hr := bitstringListCode_length_le (List.ofFn row) ((2 * width + 6) * count + 2)
    (fun w hm => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
    exact hrow i)
  simpa only [List.length_ofFn] using hr

/-- The physical unary budget fits the program and row pointers at every point of the sweep. -/
theorem buildOrdered_code_length_le {ι : Type*} [DecidableEq ι] {p : TargetRationalProgram ι}
    {count : ℕ}
    (lits : RationalProgramLiterals p) (order : ι ≃ Fin count) (k : ℕ) (h : k ≤ p.size)
    {D : Set (ι → ℝ)} (hp : p.Valid D 4) :
    ((buildOrdered lits order k h).code order).length ≤ chartTangentBudget count p.size := by
  let s := buildOrdered lits order k h
  let total := p.size + 8 * count * p.size
  let w := count + total + 5
  have hsize (j : ℕ) : j.size ≤ j := Nat.size_le.mpr Nat.lt_two_pow_self
  have hfit : s.sweep.program.size ≤ total :=
    (buildOrdered_size_le lits order k h).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)
  have hgate : s.sweep.program.size.size ≤ w := (hsize _).trans (hfit.trans (by dsimp [w]; omega))
  have hcoord : count.size ≤ w := (hsize _).trans (by dsimp [w]; omega)
  have hs := buildOrdered_valid lits order k h hp
  have hl := chartProgramWord_length_le (fun x => (order x).val) s.literals w
    (fun i => (Nat.size_le_size (order i).isLt.le).trans hcoord) hgate
    (fun i r hi => ((s.literals.fits hs i r hi).2).trans (by dsimp [w]; omega))
  have hb := chartDerivativeRows_length_le order s.sweep.derivative w hcoord hgate
  change (s.code order).length ≤ _
  unfold WithLiterals.code
  rw [pair_length]
  have hprog := hl.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hfit) 2)
  have hrows := hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) 2)
  change _ ≤ 2 * ((6 * w + 22) * total + 2) + (2 * ((2 * w + 6) * count + 2) + 4) * p.size + 4
  omega

end Sandwich.TangentSweep
