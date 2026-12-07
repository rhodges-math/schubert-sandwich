import SchubertSandwich.SchubertIntersections.FlagAction

/-! # Successive one-step flag replacements

At an adjacent label only the corresponding middle subspace may change. Iterating this
relation from the standard flag is the flag-valued image of the Bott–Samelson construction.
-/

namespace SchubertIntersections

open FlagVarieties FlagVarieties.Foundations

/-- Two complete flags agree outside the middle step selected by an adjacent label. -/
def FlagStepRelated {n : ℕ} (a : Fin (n - 1)) (F G : CoordinateFlag ℂ n) : Prop :=
  ∀ j : Fin (n + 1), j.val ≠ a.val + 1 →
    (G.step j).toSubmodule = (F.step j).toSubmodule

/-- Changing a frame preserves the intrinsic one-step relation. -/
theorem FlagStepRelated.transport {n : ℕ} {a : Fin (n - 1)} {F G : CoordinateFlag ℂ n}
    (h : FlagStepRelated a F G) (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    FlagStepRelated a (flagTransport n (g, F)) (flagTransport n (g, G)) := by
  intro j hj
  change ((G.step j).toSubmodule).map
      ((g : Matrix (Fin n) (Fin n) ℂ).toLinearEquiv' g.isUnit.invertible).toLinearMap =
    ((F.step j).toSubmodule).map
      ((g : Matrix (Fin n) (Fin n) ℂ).toLinearEquiv' g.isUnit.invertible).toLinearMap
  rw [h j hj]

/-- All flags obtainable by the specified chronological list of middle-step replacements. -/
def bottSamelsonImage {n : ℕ} (A : List (Fin (n - 1))) : Set (CoordinateFlag ℂ n) :=
  A.foldl (fun S a => {G | ∃ F ∈ S, FlagStepRelated a F G})
    {FlagScheme.standardRingFlag n ℂ}

/-- The empty construction consists exactly of the standard flag. -/
@[simp] theorem bottSamelsonImage_nil (n : ℕ) :
    bottSamelsonImage ([] : List (Fin (n - 1))) = {FlagScheme.standardRingFlag n ℂ} := rfl

/-- The final label replaces one middle subspace of a flag in the preceding image. -/
theorem mem_bottSamelsonImage_snoc {n : ℕ} (A : List (Fin (n - 1))) (a : Fin (n - 1))
    (G : CoordinateFlag ℂ n) :
    G ∈ bottSamelsonImage (A ++ [a]) ↔
      ∃ F ∈ bottSamelsonImage A, FlagStepRelated a F G := by
  simp only [bottSamelsonImage, List.foldl_append, List.foldl_cons, List.foldl_nil,
    Set.mem_ofPred_eq]

end SchubertIntersections
