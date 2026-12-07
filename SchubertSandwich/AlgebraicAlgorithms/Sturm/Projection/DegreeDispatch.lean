import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.BranchDimensions
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.SharedInputBank

/-! # All specialized degree branches of a projected query run in parallel -/

namespace RelativizedClasses

/-- The right degree is the low digit in the branch address. -/
def sturmDegreeArm (q base : ℕ) (columns : ℕ → SturmEndpointColumns) (address : ℕ) :
    SturmProjectionBranch :=
  ⟨q, base, address / 2 ^ q, address % 2 ^ q, columns address⟩

/-- The number of degree arms is the product of the two one-sided degree counts. -/
theorem sturmDegreeArm_count (q : ℕ) : 2 ^ (q + q) = 2 ^ q * 2 ^ q := pow_add _ _ _

/-- Dividing a valid arm address by the one-sided degree count gives an in-range left degree. -/
theorem sturmDegreeArm_left_lt {q : ℕ} (arm : Fin (2 ^ (q + q))) :
    arm.val / 2 ^ q < 2 ^ q :=
  (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (sturmDegreeArm_count q ▸ arm.isLt)

/-- Taking a valid arm address modulo the one-sided degree count gives an in-range right degree. -/
theorem sturmDegreeArm_right_lt {q : ℕ} (arm : Fin (2 ^ (q + q))) :
    arm.val % 2 ^ q < 2 ^ q := Nat.mod_lt _ (Nat.two_pow_pos _)

/-- Build the addressed degree arm on a source of the given literal width. -/
def sturmDegreeArmWorker (q width base : ℕ) (columns : ℕ → SturmEndpointColumns) (address : ℕ) :
    LayerSchedule :=
  (sturmDegreeArm q base columns address).schedule (bitSource width)

/-- Each degree arm consumes the specified number of source literals. -/
theorem sturmDegreeArmWorker_literalCount (q width base : ℕ) (columns : ℕ → SturmEndpointColumns)
    (i : ℕ) :
    (sturmDegreeArmWorker q width base columns i).literalCount = width := rfl

/-- The degree-arm workspace is independent of the proposed pair of degrees. -/
theorem sturmDegreeArmWorker_width (q width base : ℕ) (columns : ℕ → SturmEndpointColumns) (i : ℕ) :
    (sturmDegreeArmWorker q width base columns i).width =
      (sturmDegreeArmWorker q width base columns 0).width :=
  ((sturmDegreeArm q base columns i).schedule_dimensions (sturmDegreeArm q base columns 0) rfl
    (bitSource width)).1

/-- The degree-arm depth is independent of the proposed pair of degrees. -/
theorem sturmDegreeArmWorker_depth (q width base : ℕ) (columns : ℕ → SturmEndpointColumns) (i : ℕ) :
    (sturmDegreeArmWorker q width base columns i).depth =
      (sturmDegreeArmWorker q width base columns 0).depth :=
  ((sturmDegreeArm q base columns i).schedule_dimensions (sturmDegreeArm q base columns 0) rfl
    (bitSource width)).2

/-- Run all degree pairs on the copied previous projection row. -/
def sturmDegreeArmFrame (S : LayerSchedule) (q base : ℕ) (columns : ℕ → SturmEndpointColumns)
    : LayerSchedule :=
  sturmSharedInputBank S (2 ^ (q + q)) (sturmDegreeArmWorker q S.width base columns)

/-- The low word of an arm block is its own guarded endpoint query. -/
theorem sturmDegreeArmFrame_read (S : LayerSchedule) (q base : ℕ) (columns : ℕ →
    SturmEndpointColumns)
    (input : Fin S.literalCount → Bool) (arm : Fin (2 ^ (q + q))) (bit : Fin (2 ^ q)) :
    let W := sturmDegreeArmWorker q S.width base columns 0
    let F := sturmDegreeArmFrame S q base columns
    F.contents input F.depth (arm.val * W.width + bit.val) =
      (sturmDegreeArmWorker q S.width base columns arm.val).circuit.eval
        (fun j => S.contents input S.depth j.val) bit := by
  intro W F
  exact sturmSharedInputBank_read S (sturmDegreeArmWorker q S.width base columns)
    (sturmDegreeArmWorker_literalCount q S.width base columns)
    (fun a => sturmDegreeArmWorker_width q S.width base columns a.val)
    (fun a => sturmDegreeArmWorker_depth q S.width base columns a.val) input arm bit

/-- Combine the disjoint degree branches one bit plane at a time. -/
def sturmDegreeDispatch (S : LayerSchedule) (q base : ℕ) (columns : ℕ → SturmEndpointColumns)
    : LayerSchedule :=
  let W := sturmDegreeArmWorker q S.width base columns 0
  sturmWordDisjunction (sturmDegreeArmFrame S q base columns) (q + q) (2 ^ q)
    (fun bit arm => arm * W.width + bit)

/-- The final word is the bitwise union of the guarded arm words. -/
theorem sturmDegreeDispatch_eval (S : LayerSchedule) (q base : ℕ) (columns : ℕ →
    SturmEndpointColumns)
    (input : Fin S.literalCount → Bool) (bit : Fin (2 ^ q)) :
    (sturmDegreeDispatch S q base columns).circuit.eval input bit = decide
      (∃ arm : Fin (2 ^ (q + q)), (sturmDegreeArmWorker q S.width base columns arm.val).circuit.eval
        (fun j => S.contents input S.depth j.val) bit = true) := by
  let W := sturmDegreeArmWorker q S.width base columns 0
  let F := sturmDegreeArmFrame S q base columns
  refine (sturmWordDisjunction_eval F (q + q) (2 ^ q) (fun b i => i * W.width + b) input
    bit).trans ?_
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact exists_congr (fun arm => Iff.of_eq (congrArg (· = true)
    (sturmDegreeArmFrame_read S q base columns input arm bit)))

end RelativizedClasses
