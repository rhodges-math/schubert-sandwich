import SchubertSandwich.Permanents.ValiantCycleChoices

/-!
# Weighted loop-and-cycle gadget permanents

The two constant edge choices contribute the product of loop weights and the product of cycle
weights. This computes variable gadgets and the cancelling full clause gadget over any semiring.
-/

namespace Permanents

open Finset

/-- Each source has a loop and its successor edge, counted separately even when they coincide. -/
def loopCycleMatrix {ι R : Type*} [DecidableEq ι] [AddZeroClass R]
    (σ : Equiv.Perm ι) (loopWeight cycleWeight : ι → R) : Matrix ι ι R :=
  fun i j => (if j = i then loopWeight j else 0) +
    (if σ j = i then cycleWeight j else 0)

/-- A nonempty single cycle with loops has exactly the two weighted cover contributions. -/
theorem loopCycleMatrix_permanent {ι R : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [CommSemiring R] (σ : Equiv.Perm ι) (hcycle : σ.IsCycleOn Set.univ)
    (loopWeight cycleWeight : ι → R) :
    Matrix.permanent (loopCycleMatrix σ loopWeight cycleWeight) =
      (∏ i, loopWeight i) + ∏ i, cycleWeight i := by
  classical
  have hmatrix : (fun i j => ∑ b : Bool,
      if (if b then σ j else j) = i then (if b then cycleWeight j else loopWeight j) else 0) =
        loopCycleMatrix σ loopWeight cycleWeight := by
    funext i j
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, loopCycleMatrix]
    exact add_comm _ _
  have hchoices := permanent_edge_choices (fun j (b : Bool) => if b then σ j else j)
    (fun j (b : Bool) => if b then cycleWeight j else loopWeight j)
  rw [hmatrix] at hchoices
  rw [hchoices]
  simp_rw [cycleChoice_bijective_iff σ hcycle]
  have hne : (fun _ : ι => false) ≠ (fun _ : ι => true) := by
    intro h
    exact Bool.false_ne_true (congrFun h (Classical.choice (inferInstance : Nonempty ι)))
  calc
    _ = ∑ choice ∈ ({(fun _ : ι => false), (fun _ : ι => true)} : Finset (ι → Bool)),
        if choice = (fun _ => false) ∨ choice = (fun _ => true)
          then ∏ i, if choice i then cycleWeight i else loopWeight i else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro choice _ hnot
      have hnot' : ¬(choice = (fun _ => false) ∨ choice = (fun _ => true)) := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hnot
      exact ite_eq_right hnot'
    _ = _ := by simp [hne]

/-- Unit-weight loops and a unit-weight full cycle give the two truth assignments. -/
theorem variableCycle_permanent {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (σ : Equiv.Perm ι) (hcycle : σ.IsCycleOn Set.univ) :
    Matrix.permanent (loopCycleMatrix σ (fun _ => (1 : ℤ)) (fun _ => 1)) = 2 := by
  rw [loopCycleMatrix_permanent σ hcycle]
  simp

/-- A full clause port set cancels when the cycle weights multiply to minus one. -/
theorem clauseCycle_permanent {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (σ : Equiv.Perm ι) (hcycle : σ.IsCycleOn Set.univ) (cycleWeight : ι → ℤ)
    (hweight : (∏ i, cycleWeight i) = -1) :
    Matrix.permanent (loopCycleMatrix σ (fun _ => (1 : ℤ)) cycleWeight) = 0 := by
  rw [loopCycleMatrix_permanent σ hcycle, hweight]
  simp

end Permanents
