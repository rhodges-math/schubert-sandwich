import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelAsm.Eval

/-! # Tests selection, assembly: the selection output on a node record -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial
open scoped Polynomial

/-- The center fraction decodes to the proposed integer divided by two to the clearance exponent. -/
theorem centerFraction_value (c : ℕ) (m : ℤ) :
    (centerFraction c m).value = algebraMap ℚ GaussianRational ((m : ℚ) / 2 ^ c) := by
  apply QuadraticAlgebra.ext
  · rw [QuadraticAlgebra.algebraMap_re]
    simp [GaussianFraction.value, centerFraction]
  · rw [QuadraticAlgebra.algebraMap_im]
    simp [GaussianFraction.value, centerFraction]

/-- A bounded center numerator gives a fraction fitting the same radius and clearance budget. -/
theorem centerFraction_fits {r c : ℕ} {m : ℤ} (hm : |m| ≤ 2 ^ (r + c + 4)) :
    (centerFraction c m).Fits (r + c + 4) := by
  refine ⟨?_, ?_⟩
  · change m.natAbs + (0 : ℤ).natAbs ≤ 2 ^ (r + c + 4)
    have h : ((m.natAbs : ℕ) : ℤ) ≤ ((2 ^ (r + c + 4) : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      push_cast
      exact hm
    rw [Int.natAbs_zero, Nat.add_zero]
    exact_mod_cast h
  · exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- A successful selection always sets the first output flag. -/
theorem neffSelectionBit_some_zero {q : ℕ} (B : NeffPanelBudget) (P : ℚ[X]) (z : GaussianFraction)
    (s : RationalNeffSplit) (j : Fin (neffSelectionWidth q)) (h0 : j.val = 0) :
    neffSelectionBit B P (some (z, s)) j = true := by
  simp [neffSelectionBit, h0]

section

variable {cand pass : ℕ → ℕ → ℕ → ℕ → LayerSchedule}
  {slots : (q : ℕ) → ℚ[X] → ℕ → ℕ → Fin (2 ^ candSlotBits q) → Option ℤ}
  {cbits pbits : ℕ → ℕ → ℕ → ℕ → ℕ}
  (hC : CandGadget cand slots cbits) (hP : PassGadget pass pbits)
  {q d r c w : ℕ} {b : NeffRecursionBudget} {rec : GaussianScaledPolynomial} {P : ℚ[X]}
  (hr : b.radiusBits = r) (hc : b.clearanceBits = c)
  (h2 : 2 ≤ d) (hd : P.natDegree = d) (hv : rec.value = P.map (algebraMap ℚ GaussianRational))
  (hn : rec.numerator.natDegree ≤ d) (hf : rec.FitsPrefix (d + 1) w) (hcb : cbits d r c w < 2 ^ q)
  (hpb : pbits d r c w < 2 ^ q) (hband : 2 * d + 1 ≤ 2 ^ q)

include hC hr hc h2 hd hcb hband in
/-- The first passing option slot carries the budget's selection. -/
theorem selFlags_select :
    (firstSlotIndex (selFlags slots (b.atDegree d) q d P r c)).map (splitOf slots q P r c) =
      (b.atDegree d).select P := by
  have hsize : P.natDegree + r + c + 4 ≤ 2 ^ q := by
    have := hC.bits_ge d r c w
    omega
  have hlist := hC.list q P r c (by omega) hsize
  have hch : (List.ofFn (optionChoices q c d (slots q P r c))).filterMap id =
      rationalNeffSplitOptions P (b.atDegree d).firstShift (b.atDegree d).lastShift
        (b.atDegree d).cap (b.atDegree d).clearance := by
    rw [optionChoices_list q c d hband (slots q P r c) _ hlist]
    unfold rationalNeffSplitOptions
    rw [hd]
    subst hr hc
    rfl
  have hsel := firstRationalSplitFromSlots' P _ _ _ _ (b.atDegree d).contourRadius _ hch
  unfold NeffPanelBudget.select
  rw [← hsel]
  change (firstSlotIndex (selFlags slots (b.atDegree d) q d P r c)).map _ =
    (firstSlotIndex (selFlags slots (b.atDegree d) q d P r c)).bind _
  cases hi : firstSlotIndex (selFlags slots (b.atDegree d) q d P r c) with
  | none => rfl
  | some o =>
    have hflag := ((firstSlotIndex_spec _ o).mp hi).1
    obtain ⟨_, _, _, he⟩ := selFlags_true hflag
    rw [Option.map_some, Option.bind_some, he]

include hC hP hr hc h2 hd hv hn hf hcb hpb hband in
/-- Correctness of the selection schedule on a node record. -/
theorem selSchedule_correct
    (hL : (selSchedule cand pass q d r c).literalCount = scaledPolynomialRecordWidth q) :
    ∃ out : Option (GaussianFraction × RationalNeffSplit),
      out.map Prod.snd = (b.atDegree d).select P ∧
      (∀ z s, out = some (z, s) →
        z.value = algebraMap ℚ GaussianRational s.center ∧ z.imag = 0) ∧
      (∀ z s, out = some (z, s) → z.Fits (r + c + 4)) ∧
      ∀ j : Fin (neffSelectionWidth q),
        (selSchedule cand pass q d r c).contents
            (fun k => scaledPolynomialRecordBits rec (Fin.cast hL k))
          (selSchedule cand pass q d r c).depth j.val = neffSelectionBit (b.atDegree d) P
            out j := by
  refine ⟨(firstSlotIndex (selFlags slots (b.atDegree d) q d P r c)).map
    (fun o => (centerFraction c ((slots q P r c (slotOf q o)).getD 0), splitOf slots q P r c o)),
    ?_, ?_, ?_, ?_⟩
  · rw [Option.map_map]
    exact selFlags_select hC hr hc h2 hd hcb hband
  · intro z s h
    cases hi : firstSlotIndex (selFlags slots (b.atDegree d) q d P r c) with
    | none => rw [hi] at h; cases h
    | some o =>
      rw [hi, Option.map_some] at h
      cases h
      exact ⟨centerFraction_value c _, rfl⟩
  · intro z s h
    cases hi : firstSlotIndex (selFlags slots (b.atDegree d) q d P r c) with
    | none => rw [hi] at h; cases h
    | some o =>
      rw [hi, Option.map_some] at h
      cases h
      exact centerFraction_fits (slot_bound hC o)
  · intro j
    have hj : j.val < selRecordWidth q + 1 := by
      have := j.isLt
      unfold neffSelectionWidth at this
      unfold selRecordWidth
      omega
    refine Eq.trans (congrFun (LayerSchedule.routeInto_contents _ _ _ _) j.val) ?_
    refine Eq.trans (congrArg (fun f => (firstSlotSelect (selOptBits q) (selRecordWidth
      q)).contents f
      (firstSlotSelect (selOptBits q) (selRecordWidth q)).depth j.val)
        (final_inputs hC hP hr hc h2 hd hv hn hf hcb hpb)) ?_
    refine Eq.trans (firstSlotSelect_contents _ _ ⟨j.val, hj⟩) ?_
    cases hi : firstSlotIndex (selFlags slots (b.atDegree d) q d P r c) with
    | none => rfl
    | some o =>
      rw [Option.map_some]
      have hflag := ((firstSlotIndex_spec _ o).mp hi).1
      obtain ⟨_, _, hb, _⟩ := selFlags_true hflag
      show foundRecord _ o ⟨j.val, hj⟩ = _
      unfold foundRecord
      by_cases h0 : j.val = 0
      · rw [dite_eq_left_of_eq_true (eq_true h0)]
        exact (neffSelectionBit_some_zero _ _ _ _ j h0).symm
      · rw [dite_eq_right_of_eq_false (eq_false h0)]
        have e := pass_bits hC hP hr hc h2 hd hv hn hf hpb o hb j
        rw [ite_eq_right h0] at e
        show (pass q d r c).contents _ (pass q d r c).depth (1 + (j.val - 1)) = _
        rw [show 1 + (j.val - 1) = j.val by omega]
        exact e

end

end RelativizedClasses
