import SchubertSandwich.Permanents.WeightedContraction

/-! # One binary digit represented by three private vertices

Two disjoint two-edge branches double the remaining edge weight. A direct edge records
the current binary digit. The three private vertices carry unit loops when unused.
-/

namespace Permanents

/-- A row-entry increment in the old matrix commutes with adjoining a private vertex. -/
theorem oneOutMatrix_update_old {ι R : Type*} [DecidableEq ι] [AddMonoid R]
    (A : Matrix ι ι R) (target i k : ι) (incoming : ι → R) (outgoing c loopWeight : R) :
    (oneOutMatrix A target incoming outgoing loopWeight).updateRow (some i)
      (fun j => oneOutMatrix A target incoming outgoing loopWeight (some i) j +
        if j = some k then c else 0) =
      oneOutMatrix (A.updateRow i (fun j => A i j + if j = k then c else 0))
        target incoming outgoing loopWeight := by
  funext row col
  cases row with
  | none => cases col <;> simp [Matrix.updateRow_apply, oneOutMatrix]
  | some row =>
    cases col with
    | none =>
      by_cases h : row = i <;> simp [Matrix.updateRow_apply, oneOutMatrix, h]
    | some col =>
      by_cases h : row = i <;> simp [Matrix.updateRow_apply, oneOutMatrix, h]

/-- Incrementing the private outgoing edge changes only its outgoing weight. -/
theorem oneOutMatrix_update_outgoing {ι R : Type*} [DecidableEq ι] [AddMonoid R]
    (A : Matrix ι ι R) (target : ι) (incoming : ι → R) (outgoing c loopWeight : R) :
    (oneOutMatrix A target incoming outgoing loopWeight).updateRow (some target)
      (fun j => oneOutMatrix A target incoming outgoing loopWeight (some target) j +
        if j = none then c else 0) = oneOutMatrix A target incoming (outgoing + c) loopWeight := by
  funext row col
  cases row with
  | none => cases col <;> simp [Matrix.updateRow_apply, oneOutMatrix]
  | some row =>
    by_cases h : row = target <;>
      cases col <;> simp [Matrix.updateRow_apply, oneOutMatrix, h]

/-- Replace an edge by a digit edge and a doubled remaining weight through private vertices. -/
def binaryEdgeStep {ι R : Type*} [DecidableEq ι] [Zero R] [One R]
    (A : Matrix ι ι R) (target source : ι) (digit remaining : R) :
    Matrix (Option (Option (Option ι))) (Option (Option (Option ι))) R :=
  let base := A.updateRow target (Function.update (A target) source digit)
  let stage := oneOutMatrix base target (fun j => if j = source then remaining else 0) 0 1
  let branch := oneOutMatrix stage (some target) (fun j => if j = none then 1 else 0) 1 1
  oneOutMatrix branch (some (some target)) (fun j => if j = some none then 1 else 0) 1 1

/-- Contracting the two branches and prefix represents twice the remaining weight plus the digit. -/
theorem permanent_binaryEdgeStep {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (A : Matrix ι ι R) (target source : ι) (digit remaining : R) :
    permanent (binaryEdgeStep A target source digit remaining) =
      permanent (A.updateRow target (Function.update (A target) source
        (digit + 2 * remaining))) := by
  let base := A.updateRow target (Function.update (A target) source digit)
  let stage := oneOutMatrix base target (fun j => if j = source then remaining else 0) 0 1
  let branch := oneOutMatrix stage (some target) (fun j => if j = none then 1 else 0) 1 1
  change permanent (oneOutMatrix branch (some (some target))
    (fun j => if j = some none then 1 else 0) 1 1) = _
  rw [permanent_oneOutMatrix_unit]
  simp only [one_mul]
  rw [show branch.updateRow (some (some target))
      (fun j => branch (some (some target)) j + if j = some none then 1 else 0) =
      oneOutMatrix (stage.updateRow (some target)
        (fun j => stage (some target) j + if j = none then 1 else 0))
        (some target) (fun j => if j = none then 1 else 0) 1 1 from
      oneOutMatrix_update_old stage (some target) (some target) none _ 1 1 1]
  rw [show stage.updateRow (some target)
      (fun j => stage (some target) j + if j = none then 1 else 0) =
      oneOutMatrix base target (fun j => if j = source then remaining else 0) 1 1 by
        simpa only [zero_add] using oneOutMatrix_update_outgoing base target
          (fun j => if j = source then remaining else 0) 0 1 1]
  rw [permanent_oneOutMatrix_unit]
  simp only [one_mul]
  rw [oneOutMatrix_update_outgoing, permanent_oneOutMatrix_unit]
  congr 1
  funext i j
  by_cases hi : i = target
  · subst i
    by_cases hj : j = source
    · subst j
      simp [base, Matrix.updateRow_self, add_mul]
      ring
    · simp [base, Matrix.updateRow_self, hj]
  · simp [base, Matrix.updateRow_ne hi]

end Permanents
