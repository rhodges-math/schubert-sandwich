import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Node.Spec
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Node.Arm
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Node.Side

/-! # The split arm on a node of degree at least two -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-- **Split node.** On the record of a Valid node of degree `≥ 2`, the split arm returns the records
of the two budgeted split children, and these are node records again. -/
theorem splitArm_node {select : ℕ → ℕ → ℕ → ℕ → LayerSchedule}
    {factor : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → LayerSchedule}
    {budgetT : ℕ → ℕ → ℕ → ℕ → ℕ} {centerBits : ℕ → ℕ → ℕ → ℕ}
    {budgetF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {childBits : ℕ → ℕ → ℕ → ℕ → ℕ} {q r c m : ℕ}
    (hTs : SelectSpec select budgetT centerBits q r c)
    (hFs : FactorSpec factor budgetF childBits q r c m)
    {D bound w Wf Df : ℕ} (b : NeffRecursionBudget) (hbr : b.radiusBits = r)
    (hbc : b.clearanceBits = c) (hbm : b.matchingBits = m)
    {radius separation : ℝ} (hg : b.Guard radius separation) {P : ℚ[X]}
    (hv : b.Valid radius separation P) {rec : GaussianScaledPolynomial}
    (hrec : NeffNodeRecord D bound rec P) (hd2 : 2 ≤ P.natDegree)
    (hqD : D < 2 ^ q) (h0 : 0 < bound) (hbw : bound ≤ w) (hcb : centerBits P.natDegree r c ≤ w)
    (hchb : childBits P.natDegree r c m ≤ bound)
    (hT : budgetT P.natDegree r c w < 2 ^ q) (hF : budgetF P.natDegree r c m w < 2 ^ q)
    (hWf : ∀ k side, k < 2 ^ q → (factor q P.natDegree k r c m side).width ≤ Wf)
    (hDf : ∀ k side, k < 2 ^ q → (factor q P.natDegree k r c m side).depth ≤ Df) :
    ∃ left right : GaussianScaledPolynomial,
      NeffNodeRecord D bound left (b.split P).1 ∧ NeffNodeRecord D bound right (b.split P).2 ∧
      ∀ i : Fin (2 * scaledPolynomialRecordWidth q),
        (splitArm select factor q P.natDegree r c m Wf Df).contents (scaledPolynomialRecordBits rec)
          (splitArm select factor q P.natDegree r c m Wf Df).depth i.val =
          carryInputs (scaledPolynomialRecordBits left) (scaledPolynomialRecordBits right) i := by
  have hdD : P.natDegree ≤ D := hrec.natDegree_le'
  obtain ⟨hLs, hRs, hspec⟩ := hTs P.natDegree
  obtain ⟨out, hout, hcenter, hfits, hbits⟩ := hspec b rec P w hbr hbc hd2 rfl hrec.value_eq
    hrec.numerator_natDegree_le (hrec.fitsPrefix hbw _) hT
  have hcontents := splitArm_contents select factor q P.natDegree r c m Wf Df hLs hRs rec
    (b.atDegree P.natDegree) P out hbits
  cases out with
  | none =>
    have hsel : (b.atDegree P.natDegree).select P = none := hout.symm
    rw [b.split_of_select_none P hsel]
    refine ⟨neffOneRecord, neffOneRecord, neffOneRecord_node h0, neffOneRecord_node h0, fun i => ?_⟩
    refine (hcontents i).trans ?_
    exact ite_eq_right (by simp)
  | some zs =>
    obtain ⟨z, s⟩ := zs
    have hsel : (b.atDegree P.natDegree).select P = some s := hout.symm
    rw [b.split_of_select_some P hsel]
    obtain ⟨hzv, hzi⟩ := hcenter z s rfl
    have hzf : z.Fits w := GaussianFraction.fits_mono (hfits z s rfl) hcb
    have side_result : ∀ side : Bool, ∃ child : GaussianScaledPolynomial,
        NeffNodeRecord D bound child ((b.atDegree P.natDegree).evaluateFactor P s side) ∧
        ∀ j : Fin (scaledPolynomialRecordWidth q),
          (factorSide factor q P.natDegree r c m side Wf Df).contents
            (neffFactorInputs (q := q) rec (b.atDegree P.natDegree) P (some (z, s)))
            (factorSide factor q P.natDegree r c m side Wf Df).depth j.val =
            scaledPolynomialRecordBits child j := by
      intro side
      have hk := b.coneDegree_le hg hv hd2 hsel side
      have hkq : (b.atDegree P.natDegree).coneDegree (P.map (algebraMap ℚ GaussianRational)) s side
          < 2 ^ q := by omega
      obtain ⟨hLf, hRf, fspec⟩ := hFs P.natDegree
        ((b.atDegree P.natDegree).coneDegree (P.map (algebraMap ℚ GaussianRational)) s side) side
      obtain ⟨child, hval, him, hdeg, hre, hden, hcont⟩ := fspec b radius separation rec P w s z
        hbr hbc hbm hg hv hd2 rfl hrec.value_eq hrec.numerator_natDegree_le
        (hrec.fitsPrefix hbw _) hsel hzv hzi hzf rfl hF
      refine ⟨child, neffNodeRecord_of_child hval him hdeg hre hden (hk.trans hdD) hchb, ?_⟩
      exact factorSide_contents_some factor q P.natDegree r c m Wf Df side
        (fun k _ => (hFs P.natDegree k side).1) (fun k _ => (hFs P.natDegree k side).2.1)
        (fun k hk => hWf k side hk) (fun k hk => hDf k side hk) rec (b.atDegree P.natDegree) P z s
        child hkq (fun _ j => hcont j)
    obtain ⟨cF, hcF, hF'⟩ := side_result false
    obtain ⟨cT, hcT, hT'⟩ := side_result true
    refine ⟨cF, cT, hcF, hcT, fun i => (hcontents i).trans ?_⟩
    rw [ite_eq_left (show (some (z, s)).isSome = true from rfl)]
    exact congrArg₂ (fun u v => carryInputs u v i) (funext hF') (funext hT')

end RelativizedClasses
