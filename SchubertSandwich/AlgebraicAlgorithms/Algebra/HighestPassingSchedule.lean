import SchubertSandwich.AlgebraicAlgorithms.Algebra.FirstPassingSchedule

/-! # Read the degree or other largest passing coefficient index -/

namespace RelativizedClasses

private def reverseFlagsRoute (q i : ℕ) : AddressedGate :=
  .copy (2 ^ q - (i + 1))

/-- The initial true bit of the reversed list selects the largest original index. -/
abbrev highestPassingMask (q : ℕ) : LayerSchedule :=
  (bitSource (2 ^ q)).routeInto (firstPassingSchedule q) (reverseFlagsRoute q)

/-- Each bit of the selected address uses a separate disjunction of candidate masks. -/
def highestPassingBitRoute (q wire : ℕ) : AddressedGate :=
  let j := wire % (2 ^ q)
  let bit := wire / (2 ^ q)
  if (2 ^ q - (j + 1)).testBit bit then .copy j else .constant false

/-- A q-bit unsigned numeral for the largest passing index in the padded list. -/
abbrev highestPassingSchedule (q : ℕ) : LayerSchedule :=
  ((highestPassingMask q).routeInto ((balancedDisjunction q).replicate q)
    (highestPassingBitRoute q)).routeInto (bitSource q) (fun wire => .copy (wire * 2 ^ q))

/-- Reversing the flags gives a one-hot mask for the largest passing original index. -/
theorem firstPassing_reversed {q : ℕ} (flags : Fin (2 ^ q) → Bool) (k : Fin (2 ^ q))
    (hk : flags k = true) (later : ∀ j : Fin (2 ^ q), k.val < j.val → flags j = false)
    (i : Fin (2 ^ q)) :
    (highestPassingMask q).circuit.eval flags i = decide (i = k.rev) := by
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  have hrev : (fun j : Fin (2 ^ q) =>
      (reverseFlagsRoute q j.val).eval ((bitSource (2 ^ q)).contents flags 0)) =
      (fun j => flags j.rev) := by
    funext j
    change (bitSource (2 ^ q)).contents flags 0 (2 ^ q - (j.val + 1)) = _
    exact bitSource_contents flags j.rev
  rw [hrev, ← LayerSchedule.eval_eq_contents, firstPassingSchedule_eval]
  have opposite (i j : Fin (2 ^ q)) :
      i.val < j.val ↔ j.rev.val < i.rev.val := by
    simp only [Fin.val_rev]
    have hi := i.isLt
    have hj := j.isLt
    omega
  by_cases h : i = k.rev
  · subst i
    have no : ¬∃ j : Fin (2 ^ q), j.val < k.rev.val ∧ flags j.rev = true := by
      rintro ⟨j, hj, he⟩
      have higher := (opposite j k.rev).mp hj
      rw [Fin.rev_rev] at higher
      have hz := later j.rev higher
      rw [hz] at he
      contradiction
    simp only [Fin.rev_rev, hk, no, decide_false, Bool.not_false, Bool.and_self, decide_true]
  · have different : i.rev ≠ k := fun he => h (by rw [← he, Fin.rev_rev])
    rcases lt_or_gt_of_ne (show i.rev.val ≠ k.val from fun he => different (Fin.ext he))
      with low | high
    · have earlier := (opposite k.rev i).mpr (by rwa [Fin.rev_rev])
      have first : ∃ j : Fin (2 ^ q), j.val < i.val ∧ flags j.rev = true := by
        refine ⟨k.rev, earlier, ?_⟩
        rwa [Fin.rev_rev]
      simp only [h, decide_false, first, decide_true, Bool.not_true, Bool.and_false]
    · simp only [h, decide_false, later i.rev high, Bool.false_and]

private def highestPassingBitInputs {q : ℕ} (k : Fin (2 ^ q)) (bit : Fin q) (j : Fin
    (2 ^ q)) : Bool :=
  j.rev.val.testBit bit.val && decide (j = k.rev)

private theorem highestPassingBitRoute_packed {q : ℕ} (flags : Fin (2 ^ q) → Bool) (k : Fin (2 ^ q))
    (hk : flags k = true) (later : ∀ j : Fin (2 ^ q), k.val < j.val → flags j = false) :
    (fun w : Fin ((balancedDisjunction q).replicate q).literalCount =>
      (highestPassingBitRoute q w.val).eval ((highestPassingMask q).contents
        flags (highestPassingMask q).depth)) =
      (balancedDisjunction q).packBlocks (highestPassingBitInputs k) := by
  funext wire
  obtain ⟨bit, j, hw⟩ := exists_block_address wire
  simp only [highestPassingBitRoute, LayerSchedule.packBlocks, hw, block_address_div bit j,
    block_address_mod bit j, dite_eq_left j.isLt, highestPassingBitInputs]
  have htest : (2 ^ q - (j.val + 1)).testBit bit.val = j.rev.val.testBit bit.val := rfl
  rw [htest]
  by_cases h : j.rev.val.testBit bit.val = true
  · rw [ite_eq_left h, h, Bool.true_and, AddressedGate.eval, ← LayerSchedule.eval_eq_contents]
    exact firstPassing_reversed flags k hk later j
  · have hfalse : j.rev.val.testBit bit.val = false := Bool.eq_false_iff.mpr h
    rw [ite_eq_right h, hfalse, Bool.false_and, AddressedGate.eval]

/-- If k passes and no later index passes, the returned numeral is k. -/
theorem highestPassingSchedule_eval {q : ℕ} (flags : Fin (2 ^ q) → Bool) (k : Fin (2 ^ q))
    (hk : flags k = true) (later : ∀ j : Fin (2 ^ q), k.val < j.val → flags j = false)
    (bit : Fin q) :
    (highestPassingSchedule q).circuit.eval flags bit = k.val.testBit bit.val := by
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents,
    AddressedGate.eval]
  rw [LayerSchedule.routeInto_contents, highestPassingBitRoute_packed flags k hk later]
  let j : Fin (2 ^ q) := 0
  change ((balancedDisjunction q).replicate q).contents
    ((balancedDisjunction q).packBlocks (highestPassingBitInputs k)) (balancedDisjunction q).depth
    (bit.val * 2 ^ q + j.val) = _
  rw [LayerSchedule.replicate_contents]
  change (balancedDisjunction q).contents (highestPassingBitInputs k bit) _ ((0 : Fin 1).val) = _
  rw [← LayerSchedule.eval_eq_contents, balancedDisjunction_eval]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, highestPassingBitInputs, Bool.and_eq_true]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa only [Fin.rev_rev] using hj
  · intro h
    exact ⟨k.rev, by rwa [Fin.rev_rev], rfl⟩

end RelativizedClasses
