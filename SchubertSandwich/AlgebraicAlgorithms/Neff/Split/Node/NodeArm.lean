import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Node.Record

/-! # The node arm: small branch or split arm -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

section

variable (select : ℕ → ℕ → ℕ → ℕ → LayerSchedule)
  (factor : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → LayerSchedule) (q d r c m Wf Df : ℕ)

/-- The node arm is the small branch for `d ≤ 1` and the split arm otherwise. -/
theorem nodeArm_contents (input : Fin (scaledPolynomialRecordWidth q) → Bool)
    (i : Fin (2 * scaledPolynomialRecordWidth q)) :
    (nodeArm select factor q d r c m Wf Df).contents input
        (nodeArm select factor q d r c m Wf Df).depth i.val =
      if d ≤ 1 then (smallBranch q).contents input (smallBranch q).depth i.val
      else (splitArm select factor q d r c m Wf Df).contents input
        (splitArm select factor q d r c m Wf Df).depth i.val := by
  refine (flagMux_contents (smallBranch q) (splitArm select factor q d r c m Wf Df)
    (2 * scaledPolynomialRecordWidth q) (decide (d ≤ 1)) rfl rfl rfl input i).trans ?_
  by_cases h : d ≤ 1
  · simp only [h, decide_true, ite_true]
  · simp only [h, decide_false, ite_false, Bool.false_eq_true]
    rfl

end

end RelativizedClasses
