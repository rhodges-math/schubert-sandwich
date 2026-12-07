import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Node.Record

/-! # Contents of the split arm and the node arm at a fixed degree -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

section

variable (select : ℕ → ℕ → ℕ → ℕ → LayerSchedule)
  (factor : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → LayerSchedule) (q d r c m Wf Df : ℕ)

/-- The split arm returns both factor sides (on the factor input) if a split was found, and two
constant-one records otherwise. -/
theorem splitArm_contents
    (hLs : (select q d r c).literalCount = scaledPolynomialRecordWidth q)
    (hRs : (select q d r c).resultCount = neffSelectionWidth q)
    (rec : GaussianScaledPolynomial) (B : NeffPanelBudget) (P : ℚ[X])
    (out : Option (GaussianFraction × RationalNeffSplit))
    (hsel : ∀ j : Fin (neffSelectionWidth q),
      (select q d r c).contents (fun k => scaledPolynomialRecordBits rec (Fin.cast hLs k))
        (select q d r c).depth j.val = neffSelectionBit B P out j)
    (i : Fin (2 * scaledPolynomialRecordWidth q)) :
    (splitArm select factor q d r c m Wf Df).contents (scaledPolynomialRecordBits rec)
        (splitArm select factor q d r c m Wf Df).depth i.val =
      if out.isSome then
        carryInputs
          (fun j : Fin (scaledPolynomialRecordWidth q) =>
            (factorSide factor q d r c m false Wf Df).contents (neffFactorInputs (q :=
              q) rec B P out)
              (factorSide factor q d r c m false Wf Df).depth j.val)
          (fun j : Fin (scaledPolynomialRecordWidth q) =>
            (factorSide factor q d r c m true Wf Df).contents (neffFactorInputs (q :=
              q) rec B P out)
              (factorSide factor q d r c m true Wf Df).depth j.val) i
      else carryInputs (scaledPolynomialRecordBits (q := q) neffOneRecord)
        (scaledPolynomialRecordBits (q := q) neffOneRecord) i := by
  rw [LayerSchedule.routeInto_contents]
  have hin : (fun i : Fin (foundSelect (factorSide factor q d r c m false Wf Df)
        (factorSide factor q d r c m true Wf Df)
        (bitSource (scaledPolynomialRecordWidth q + neffSelectionWidth q)) q
        (scaledPolynomialRecordWidth q)).literalCount =>
      (AddressedGate.copy i.val).eval
        ((appendSchedule (select q d r c) (scaledPolynomialRecordWidth q)).contents
          (scaledPolynomialRecordBits rec)
          (appendSchedule (select q d r c) (scaledPolynomialRecordWidth q)).depth)) =
      neffFactorInputs (q := q) rec B P out := by
    funext i
    exact appendSchedule_contents (select q d r c) hLs hRs (scaledPolynomialRecordBits rec)
      (neffSelectionBit B P out) hsel i
  rw [hin]
  have hS : 0 < neffSelectionWidth q := by change 0 < 1 + 3 * 2 ^ q + 3 * 2 ^ q; omega
  have hW : scaledPolynomialRecordWidth q <
      scaledPolynomialRecordWidth q + neffSelectionWidth q := by omega
  have hF : (bitSource (scaledPolynomialRecordWidth q + neffSelectionWidth q)).contents
      (neffFactorInputs (q := q) rec B P out ∘ Fin.cast rfl)
      (bitSource (scaledPolynomialRecordWidth q + neffSelectionWidth q)).depth
      (scaledPolynomialRecordWidth q) = out.isSome := by
    refine (bitSource_contents _ ⟨scaledPolynomialRecordWidth q, hW⟩).trans ?_
    change neffFactorInputs (q := q) rec B P out ⟨scaledPolynomialRecordWidth q, hW⟩ = _
    unfold neffFactorInputs
    rw [dite_eq_right (lt_irrefl _)]
    refine (congrArg (neffSelectionBit B P out)
      (Fin.ext (b := (⟨0, hS⟩ : Fin (neffSelectionWidth q))) (Nat.sub_self _))).trans ?_
    exact neffSelectionBit_found B P out hS
  exact foundSelect_contents (factorSide factor q d r c m false Wf Df)
    (factorSide factor q d r c m true Wf Df)
    (bitSource (scaledPolynomialRecordWidth q + neffSelectionWidth q)) q
    (scaledPolynomialRecordWidth q) rfl rfl rfl rfl hW
    (neffFactorInputs (q := q) rec B P out) out.isSome _ _ (fun _ => rfl) (fun _ => rfl) hF i

end

end RelativizedClasses
