import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Node.Record

/-! # A factor side in the found case -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

section

variable (select : ℕ → ℕ → ℕ → ℕ → LayerSchedule)
  (factor : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → LayerSchedule) (q d r c m Wf Df : ℕ)

/-- In the found case, a factor side returns the Factors layer's child record, provided the cone
degree of the side is below `2 ^ q`. -/
theorem factorSide_contents_some (side : Bool)
    (hLf : ∀ k, k < 2 ^ q → (factor q d k r c m side).literalCount =
      scaledPolynomialRecordWidth q + neffSelectionWidth q)
    (hRf : ∀ k, k < 2 ^ q → (factor q d k r c m side).resultCount = scaledPolynomialRecordWidth q)
    (hWf : ∀ k, k < 2 ^ q → (factor q d k r c m side).width ≤ Wf)
    (hDf : ∀ k, k < 2 ^ q → (factor q d k r c m side).depth ≤ Df)
    (rec : GaussianScaledPolynomial) (B : NeffPanelBudget) (P : ℚ[X]) (z : GaussianFraction)
    (s : RationalNeffSplit) (child : GaussianScaledPolynomial)
    (hk : B.coneDegree (P.map (algebraMap ℚ GaussianRational)) s side < 2 ^ q)
    (hchild : ∀ (hL : (factor q d (B.coneDegree (P.map (algebraMap ℚ GaussianRational)) s side)
        r c m side).literalCount = scaledPolynomialRecordWidth q + neffSelectionWidth q)
      (j : Fin (scaledPolynomialRecordWidth q)),
      (factor q d (B.coneDegree (P.map (algebraMap ℚ GaussianRational)) s side) r c m side).contents
        (fun i => neffFactorInputs (q := q) rec B P (some (z, s)) (Fin.cast hL i))
        (factor q d (B.coneDegree (P.map (algebraMap ℚ GaussianRational)) s side) r c m side).depth
          j.val = scaledPolynomialRecordBits child j)
    (j : Fin (scaledPolynomialRecordWidth q)) :
    (factorSide factor q d r c m side Wf Df).contents (neffFactorInputs (q := q) rec B P
      (some (z, s)))
        (factorSide factor q d r c m side Wf Df).depth j.val = scaledPolynomialRecordBits
          child j := by
  let W := scaledPolynomialRecordWidth q
  have ho : W + coneOffset q side + 2 ^ q ≤ W + neffSelectionWidth q := by
    change W + (1 + 3 * 2 ^ q + (side.toNat + 1) * 2 ^ q) + 2 ^ q ≤ W + (1 + 3 * 2 ^ q + 3 * 2 ^ q)
    cases side <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  have hin : ∀ b : Fin (2 ^ q), neffFactorInputs (q := q) rec B P (some (z, s))
      ⟨W + coneOffset q side + b.val, by have := b.isLt; omega⟩ =
      modularBit (((B.coneDegree (P.map (algebraMap ℚ GaussianRational)) s side : ℕ)) :
        ZMod (2 ^ (2 ^ q))) b := by
    intro b
    have hb := b.isLt
    unfold neffFactorInputs
    rw [dite_eq_right (show ¬ (W + coneOffset q side + b.val < W) by omega)]
    have hcb : coneOffset q side + b.val < neffSelectionWidth q := by omega
    refine (congrArg (neffSelectionBit B P (some (z, s)))
      (Fin.ext (b := (⟨coneOffset q side + b.val, hcb⟩ : Fin (neffSelectionWidth q)))
        (show W + coneOffset q side + b.val - W = coneOffset q side + b.val by omega))).trans ?_
    exact neffSelectionBit_cone B P z s side b hcb
  refine (wordDispatch_contents (fun k => factor q d k r c m side) Wf Df W hLf hRf hWf hDf ho hk
    (neffFactorInputs (q := q) rec B P (some (z, s))) hin j.val j.isLt).trans ?_
  exact hchild _ j

end

end RelativizedClasses
