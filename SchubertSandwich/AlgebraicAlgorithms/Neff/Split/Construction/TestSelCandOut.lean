import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelCandValBounds2
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.TestSelCandArm3
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction2.TestSelCandSlots

/-! # Candidate bank: the output registers of a slot are its candidate -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

section Out

variable {rec : GaussianScaledPolynomial} {P : ℚ[X]} {q d r c s : ℕ}

/-- The offset cycles through five even grid displacements from minus four to four. -/
theorem offVal_eq (s : ℕ) : offVal s = 2 * ((s % 16 % 5 : ℕ) : ℤ) - 4 := by
  have h5 : s % 16 % 5 < 5 := Nat.mod_lt _ (by norm_num)
  unfold offVal
  split_ifs with h
  · rcases (show s % 16 % 5 = 0 ∨ s % 16 % 5 = 1 by omega) with h0 | h0 <;> rw [h0] <;> norm_num
  · rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring

/-- The clamped register agrees with the grid index of the rational candidate displacement. -/
theorem cv26_eq_grid (z : ℚ) (h22 : cv22 rec q d r c s = ⌊(2 : ℚ) ^ c * (z / 2)⌋) :
    cv26 rec q d r c s = gridIndex r c z := by
  rw [gridIndex_clamp]
  unfold cv26 cv25 cv24 cv23
  rw [h22]
  have hlo : loVal r c = -(2 : ℤ) ^ (r + c - 1) := rfl
  have hhi : ((min 1 (r + c) * 2 ^ (r + c - 1) : ℕ) : ℤ) = hiVal r c := rfl
  have hlh : loVal r c ≤ hiVal r c := by
    have : (0 : ℤ) < 2 ^ (r + c - 1) := by positivity
    have : (0 : ℤ) ≤ hiVal r c := by unfold hiVal; positivity
    rw [hlo]; linarith
  rw [← hlo, hhi]
  revert hlh
  generalize loVal r c = lo
  generalize ⌊(2 : ℚ) ^ c * (z / 2)⌋ = F
  generalize hiVal r c = hi
  intro hlh
  split_ifs <;> simp only [min_def, max_def] <;> split_ifs <;> omega

/-- The last displacement register holds the moved rounded numerator with the chosen grid offset. -/
theorem cand_tail (hP : rec.value = P.map (algebraMap ℚ GaussianRational))
    (hdeg : rec.numerator.natDegree ≤ d) (z : ℚ)
    (h22 : cv22 rec q d r c s = ⌊(2 : ℚ) ^ c * (z / 2)⌋) :
    cv44 rec q d r c s = moveNumer P c (2 * gridIndex r c z + 2 * ((s % 16 % 5 : ℕ) : ℤ) - 4) := by
  have e28 : cv28 rec q d r c s = 2 * gridIndex r c z + 2 * ((s % 16 % 5 : ℕ) : ℤ) - 4 := by
    show cv26 rec q d r c s + cv26 rec q d r c s + offVal s = _
    rw [cv26_eq_grid z h22, offVal_eq]
    ring
  obtain ⟨-, -, -, e29, e30⟩ := cv28_bounds (rec := rec) (q := q) (d := d) (r := r) (c :=
    c) (s := s)
  have e31 : cv31 rec q d r c s = cv28 rec q d r c s - 2 := by unfold cv31; ring
  have e35 : cv35 rec q d r c s =
      evalNumer rec d c (cv28 rec q d r c s) * evalNumer rec d c (cv28 rec q d r c s + 1) := by
    unfold cv35 cv33 cv32
    rw [e29]
  have e36 : cv36 rec q d r c s =
      evalNumer rec d c (cv28 rec q d r c s) * evalNumer rec d c (cv28 rec q d r c s - 1) := by
    unfold cv36 cv34 cv32
    rw [e30]
  have e44 : cv44 rec q d r c s =
      if cv32 rec q d r c s = 0 then cv28 rec q d r c s - 2
      else if cv35 rec q d r c s ≤ 0 then cv28 rec q d r c s - 1
      else if cv36 rec q d r c s ≤ 0 then cv28 rec q d r c s + 1 else cv28 rec q d r c s := by
    unfold cv44 cv43 cv42 cv41 cv40 cv37 cv38 cv39
    rw [e29, e30, e31]
    generalize cv32 rec q d r c s = a
    generalize cv35 rec q d r c s = b
    generalize cv36 rec q d r c s = e
    generalize cv28 rec q d r c s = m
    split_ifs <;> omega
  rw [e44, moveNumer_signs hP hdeg c, ← e28, ← e35, ← e36]
  rfl

/-- The three zero-offset choices all return the same rational value. -/
theorem getD_same (t : ℚ) (k : ℕ) : [t, t + 0, t - 0].getD k t = t := by
  rcases k with _ | _ | _ | k <;> simp

/-- For each active slot the three-way choice adds the offset with its stored sign. -/
theorem getD_sigma (T O : ℚ) {s : ℕ} (hpt : s % 16 < 15) :
    [T, T + O, T - O].getD (s % 16 / 5) T = T + (sigmaVal s : ℚ) * O := by
  rcases (show s % 16 / 5 = 0 ∨ s % 16 / 5 = 1 ∨ s % 16 / 5 = 2 by omega) with h | h | h <;>
    simp [sigmaVal, h, sub_eq_add_neg]

/-- The final validity bit is one exactly for a static slot with a mean or valid quotient root. -/
theorem cv45_eq_one_iff : cv45 rec q d r c s = 1 ↔
    SlotStatic q d r c s ∧ (SlotMean s ∨ cv6 rec q d r c s = 1) := ite_eq_one _

/-- The final validity bit and moved numerator encode the optional mathematical candidate. -/
theorem cand_key (hd : 2 ≤ d) (hPd : P.natDegree = d)
    (hP : rec.value = P.map (algebraMap ℚ GaussianRational)) (hdeg : rec.numerator.natDegree ≤ d) :
    slotValue q P r c s = if cv45 rec q d r c s = 1 then some (cv44 rec q d r c s) else none := by
  unfold slotValue
  rw [hPd]
  by_cases hpt : s % 16 < 15
  · rw [ite_eq_left hpt]
    by_cases hm : s / 16 = 0
    · rw [ite_eq_left hm, ite_eq_left (cv45_eq_one_iff.mpr ⟨⟨hpt, Or.inl hm⟩, Or.inl hm⟩)]
      refine congrArg some ?_
      unfold blockNumer
      rw [getD_same]
      refine (cand_tail hP hdeg (meanPoint P) ?_).symm
      have hm' : SlotMean s := hm
      unfold cv22 numVal denVal
      rw [ite_eq_left hm', ite_eq_left hm', meanPoint_half (by omega) hPd hP]
      congr 2
      unfold cv20 cv21
      push_cast
      ring
    · rw [ite_eq_right hm]
      by_cases hr : (s / 16 - 1) / 2 ^ q < r + c + d + 2 ∧ (s / 16 - 1) % 2 ^ q < d
      · rw [ite_eq_left hr]
        have hE : slotE q d r c s = (s / 16 - 1) / 2 ^ q := by
          unfold slotE; exact min_eq_left (by omega)
        have hJ : slotJIdx q d s = (s / 16 - 1) % 2 ^ q := by
          unfold slotJIdx; exact min_eq_left (by omega)
        obtain ⟨hU, hV⟩ := cU_natDegree (rec := rec) (s := s) (q := q) (r := r) (c :=
          c) hd hPd hP hdeg
        have hg : groupRoot P c ((s / 16 - 1) / 2 ^ q) ((s / 16 - 1) % 2 ^ q) =
            if cv6 rec q d r c s = 1 then
              some ((cv1 rec q d r c s : ℚ) / (cv2 rec q d r c s) - (cv4 rec q d r c s : ℚ) /
                (cv5 rec q d r c s))
            else none := by
          rw [groupRoot_eq (by omega) hPd hP hdeg]
          have e1 : shiftComp rec d ((s / 16 - 1) / 2 ^ q - (c + d)) (c + d - (s / 16 - 1)
            / 2 ^ q) false =
              cU rec q d r c s := by unfold cU slotEp slotEm; rw [hE]
          have e2 : shiftComp rec d ((s / 16 - 1) / 2 ^ q - (c + d)) (c + d - (s / 16 - 1)
            / 2 ^ q) true =
              cV rec q d r c s := by unfold cV slotEp slotEm; rw [hE]
          have e3 : d - 1 - (s / 16 - 1) % 2 ^ q = slotJ q d s := by unfold slotJ; rw [hJ]
          rw [e1, e2, e3, int_quotientRootAt _ _ (by omega) hU hV (slotJ_succ_le s (by omega))]
          by_cases h6 : cv6 rec q d r c s = 1
          · rw [ite_eq_left (cv6_eq_one_iff.mp h6), ite_eq_left h6]
            rfl
          · rw [ite_eq_right (fun h => h6 (cv6_eq_one_iff.mpr h)), ite_eq_right h6]
        rw [hg]
        by_cases h6 : cv6 rec q d r c s = 1
        · rw [ite_eq_left h6, ite_eq_left (cv45_eq_one_iff.mpr ⟨⟨hpt, Or.inr hr⟩, Or.inr h6⟩)]
          refine congrArg some ?_
          unfold blockNumer
          refine (cand_tail hP hdeg _ ?_).symm
          obtain ⟨h2, h5⟩ := cv25_nonzero hd hPd hP hdeg h6
          have hm' : ¬ SlotMean s := hm
          unfold cv22 numVal denVal cv18 cv19
          rw [ite_eq_right hm', ite_eq_right hm', ite_eq_left h6, ite_eq_left h6]
          congr 2
          have hrp := root_point_half (cv1 rec q d r c s) (cv2 rec q d r c s) (cv4 rec q d r c s)
            (cv5 rec q d r c s) h2 h5 d (slotEp q d r c s) (slotEm q d r c s) (sigmaVal s)
          have hO : (d : ℚ) * 2 ^ slotExponent c d ((s / 16 - 1) / 2 ^ q) =
              (d : ℚ) * 2 ^ slotEp q d r c s / 2 ^ slotEm q d r c s := by
            rw [slotExponent_eq]
            unfold slotEp slotEm
            rw [hE]
          rw [getD_sigma _ _ hpt, hO]
          exact hrp.symm
        · rw [ite_eq_right h6, ite_eq_right]
          · rfl
          · intro h
            rcases (cv45_eq_one_iff.mp h).2 with h' | h'
            · exact hm h'
            · exact h6 h'
      · rw [ite_eq_right hr, ite_eq_right]
        intro h
        rcases (cv45_eq_one_iff.mp h).1.2 with h' | h'
        · exact hm h'
        · exact hr h'
  · rw [ite_eq_right hpt, ite_eq_right]
    intro h
    exact hpt (cv45_eq_one_iff.mp h).1.1

/-- The final two words give the optional slot's presence and integer value, defaulting to zero. -/
theorem cand_out (hd : 2 ≤ d) (hPd : P.natDegree = d)
    (hP : rec.value = P.map (algebraMap ℚ GaussianRational)) (hdeg : rec.numerator.natDegree ≤ d) :
    (cv45 rec q d r c s = 1 ↔ (slotValue q P r c s).isSome) ∧
      cv46 rec q d r c s = (slotValue q P r c s).getD 0 := by
  rw [cand_key hd hPd hP hdeg]
  unfold cv46
  by_cases h : cv45 rec q d r c s = 1
  · simp [h]
  · simp [h]

end Out

end RelativizedClasses
