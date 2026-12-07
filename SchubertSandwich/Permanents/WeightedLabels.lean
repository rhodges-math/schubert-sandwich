import SchubertSandwich.Permanents.WeightedEnumeration
import Mathlib.Tactic.FinCases

/-! # Labels of private binary-gadget vertices

The three private vertices at a digit are its prefix and two branches. Labelling them
by digit and part makes the recursive private-vertex construction agree with the flat
row-major enumeration used by the graph program.
-/

namespace Permanents

/-- Label one private triple by prefix zero and branches one and two. -/
def tripleLabelEquiv {ι : Type*} : Option (Option (Option ι)) ≃ ι ⊕ Fin 3 where
  toFun
    | none => .inr 2
    | some none => .inr 1
    | some (some none) => .inr 0
    | some (some (some i)) => .inl i
  invFun
    | .inl i => some (some (some i))
    | .inr part => if part = 0 then some (some none) else if part = 1 then some none else none
  left_inv vertex := by rcases vertex with _ | (_ | (_ | i)) <;> rfl
  right_inv vertex := by
    cases vertex with
    | inl i => rfl
    | inr part => fin_cases part <;> rfl

/-- The newest triple is stage zero; the remaining private stages shift by one. -/
def binaryLabelStep {ι : Type*} (depth : ℕ) :
    Option (Option (Option ι)) ⊕ (Fin depth × Fin 3) ≃
      ι ⊕ (Fin (depth + 1) × Fin 3) where
  toFun
    | .inl vertex => match tripleLabelEquiv vertex with
      | .inl i => .inl i
      | .inr part => .inr (0, part)
    | .inr vertex => .inr (vertex.1.succ, vertex.2)
  invFun
    | .inl i => .inl (some (some (some i)))
    | .inr vertex => Fin.cases (.inl (tripleLabelEquiv.symm (.inr vertex.2)))
      (fun stage => .inr (stage, vertex.2)) vertex.1
  left_inv vertex := by
    cases vertex with
    | inl vertex => rcases vertex with _ | (_ | (_ | i)) <;> rfl
    | inr vertex => rfl
  right_inv vertex := by
    cases vertex with
    | inl i => rfl
    | inr vertex =>
      rcases vertex with ⟨stage, part⟩
      refine Fin.cases ?_ (fun stage => ?_) stage
      · change ((match tripleLabelEquiv (tripleLabelEquiv.symm (Sum.inr part : ι ⊕ Fin 3)) with
          | Sum.inl i => Sum.inl i
          | Sum.inr p => Sum.inr (0, p)) : ι ⊕ (Fin (depth + 1) × Fin 3)) = Sum.inr (0, part)
        rw [Equiv.apply_symm_apply]
      · rfl

/-- Separate the original vertices from the digit-indexed private triples. -/
def binaryExpansionLabels {ι : Type*} (depth : ℕ) :
    BinaryExpansionIndex ι depth ≃ ι ⊕ (Fin depth × Fin 3) :=
  match depth with
  | 0 =>
    { toFun := Sum.inl
      invFun := Sum.elim id (fun vertex => Fin.elim0 vertex.1)
      left_inv := fun _ => rfl
      right_inv := fun vertex => by
        cases vertex with
        | inl i => rfl
        | inr vertex => exact Fin.elim0 vertex.1 }
  | depth + 1 => (binaryExpansionLabels depth).trans (binaryLabelStep depth)

/-- The original-vertex inclusion is precisely the left summand of the labels. -/
theorem binaryExpansionLabels_inclusion {ι : Type*} (depth : ℕ) (i : ι) :
    binaryExpansionLabels depth (binaryExpansionInclusion depth i) = .inl i := by
  induction depth generalizing ι with
  | zero => rfl
  | succ depth ih =>
    change binaryLabelStep depth (binaryExpansionLabels depth
      (binaryExpansionInclusion depth (some (some (some i))))) = _
    rw [ih]
    rfl

/-- Inverting an original-vertex label gives its canonical inclusion. -/
theorem binaryExpansionLabels_symm_old {ι : Type*} (depth : ℕ) (i : ι) :
    (binaryExpansionLabels depth).symm (.inl i) = binaryExpansionInclusion depth i :=
  (binaryExpansionLabels depth).symm_apply_eq.mpr (binaryExpansionLabels_inclusion depth i).symm

/-- Stage zero labels the triple adjoined before the remaining expansion. -/
theorem binaryExpansionLabels_symm_zero {ι : Type*} (depth : ℕ) (part : Fin 3) :
    (binaryExpansionLabels (ι := ι) (depth + 1)).symm (.inr (0, part)) =
      binaryExpansionInclusion depth (tripleLabelEquiv.symm (.inr part)) := by
  change (binaryExpansionLabels depth).symm (.inl (tripleLabelEquiv.symm (.inr part))) = _
  exact binaryExpansionLabels_symm_old _ _

/-- A successor stage is a private vertex of the remaining expansion. -/
theorem binaryExpansionLabels_symm_succ {ι : Type*} (depth : ℕ)
    (stage : Fin depth) (part : Fin 3) :
    (binaryExpansionLabels (ι := ι) (depth + 1)).symm (.inr (stage.succ, part)) =
      (binaryExpansionLabels (ι := Option (Option (Option ι))) depth).symm
        (.inr (stage, part)) := rfl

end Permanents
