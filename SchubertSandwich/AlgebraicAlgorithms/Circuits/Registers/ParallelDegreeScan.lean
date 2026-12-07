import SchubertSandwich.AlgebraicAlgorithms.Algebra.HighestPassingSchedule
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ConvolutionSeparated

/-! # Parallel degree scan of a modular polynomial's dense coefficient prefix -/

namespace RelativizedClasses

open Polynomial

/-- A word is nonzero exactly when its fixed-width encoding has a true bit. -/
theorem exists_modularBit_iff {W : ℕ} (x : ZMod (2 ^ W)) :
    (∃ i, modularBit x i = true) ↔ x ≠ 0 := by
  let _ : NeZero (2 ^ W : ℕ) := ⟨by positivity⟩
  constructor
  · rintro ⟨i, hi⟩ rfl
    simp only [modularBit, ZMod.val_zero, Nat.zero_testBit, Bool.false_eq_true] at hi
  · intro hx
    by_contra! hn
    apply hx
    apply (ZMod.val_eq_zero x).mp
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    by_cases h : i < W
    · exact Bool.eq_false_iff.mpr (hn ⟨i, h⟩)
    · exact Nat.testBit_lt_two_pow (x.val_lt.trans_le (Nat.pow_le_pow_right (by decide)
      (le_of_not_gt h)))

/-- Each word is reduced to a single flag, then the largest nonzero flag is encoded. -/
abbrev parallelDegreeSchedule (q : ℕ) : LayerSchedule :=
  ((balancedDisjunction q).replicate (2 ^ q)).routeInto (highestPassingSchedule q)
    (fun i => .copy (i * 2 ^ q))

private theorem coefficientNonzeroBank_bit {q : ℕ} (p : (ZMod (2 ^ (2 ^ q)))[X])
    (coefficient : Fin (2 ^ q)) :
    ((balancedDisjunction q).replicate (2 ^ q)).contents (polynomialPrefixBits p)
      (balancedDisjunction q).depth (coefficient.val * 2 ^ q) =
      decide (p.coeff coefficient.val ≠ 0) := by
  let n := 2 ^ q
  let S := balancedDisjunction q
  let bits := fun j : Fin n => modularBit (p.coeff j.val)
  have hbits : polynomialPrefixBits p = S.packBlocks bits := by
    funext wire
    obtain ⟨row, bit, he⟩ := exists_block_address wire
    have hw : wire = polynomialPrefixAddress row bit := Fin.ext he
    rw [hw, polynomialPrefixBits_at]
    change _ = S.packBlocks bits ⟨row.val * n + bit.val, block_address_lt row bit⟩
    simp only [S, n, LayerSchedule.packBlocks, block_address_div row bit, block_address_mod row bit,
      dite_eq_left bit.isLt, bits]
  rw [hbits]
  let zero : Fin n := 0
  change (S.replicate n).contents _ S.depth (coefficient.val * S.width + zero.val) = _
  rw [S.replicate_contents bits S.depth coefficient zero]
  change S.contents (bits coefficient) S.depth ((0 : Fin 1).val) = _
  rw [← S.eval_eq_contents, balancedDisjunction_eval]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, bits, exists_modularBit_iff]

/-- The circuit returns the binary degree of any nonzero fitting polynomial. -/
theorem parallelDegreeSchedule_eval {q : ℕ} (p : (ZMod (2 ^ (2 ^ q)))[X])
    (hp : p ≠ 0) (fit : p.natDegree < 2 ^ q) (bit : Fin q) :
    (parallelDegreeSchedule q).circuit.eval (polynomialPrefixBits p) bit =
      p.natDegree.testBit bit.val := by
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  have h : (fun j : Fin (2 ^ q) => (AddressedGate.copy (j.val * 2 ^ q)).eval
      (((balancedDisjunction q).replicate (2 ^ q)).contents (polynomialPrefixBits p)
        (balancedDisjunction q).depth)) = fun j => decide (p.coeff j.val ≠ 0) :=
    funext (coefficientNonzeroBank_bit p)
  rw [h, ← LayerSchedule.eval_eq_contents]
  apply highestPassingSchedule_eval _ ⟨p.natDegree, fit⟩
  · exact decide_eq_true (Polynomial.leadingCoeff_ne_zero.mpr hp)
  · intro j hj
    exact decide_eq_false (fun h => h (coeff_eq_zero_of_natDegree_lt hj))

/-- Select the coefficient degree as a Boolean mask in increasing index order. -/
abbrev parallelDegreeMask (q : ℕ) : LayerSchedule :=
  (((balancedDisjunction q).replicate (2 ^ q)).routeInto (highestPassingMask q)
    (fun i => .copy (i * 2 ^ q))).routeInto (bitSource (2 ^ q))
      (fun i => .copy (2 ^ q - (i + 1)))

/-- Exactly one slot is selected for a nonzero polynomial that fits the prefix. -/
theorem parallelDegreeMask_eval {q : ℕ} (p : (ZMod (2 ^ (2 ^ q)))[X])
    (hp : p ≠ 0) (fit : p.natDegree < 2 ^ q) (i : Fin (2 ^ q)) :
    (parallelDegreeMask q).circuit.eval (polynomialPrefixBits p) i = decide (i.val
      = p.natDegree) := by
  let S := highestPassingMask q
  let G := (balancedDisjunction q).replicate (2 ^ q)
  let seed := polynomialPrefixBits p
  let k : Fin (2 ^ q) := ⟨p.natDegree, fit⟩
  let flags := fun j : Fin (2 ^ q) => decide (p.coeff j.val ≠ 0)
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents,
    AddressedGate.eval]
  change (G.routeInto S (fun i => .copy (i * 2 ^ q))).contents seed _ i.rev.val = _
  rw [LayerSchedule.routeInto_contents]
  have hflags : (fun j : Fin (2 ^ q) => (AddressedGate.copy (j.val * 2 ^ q)).eval
      (G.contents seed G.depth)) = flags := funext (coefficientNonzeroBank_bit p)
  rw [hflags, ← S.eval_eq_contents flags i.rev]
  have hk : flags k = true := decide_eq_true (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hzero (j : Fin (2 ^ q)) (hj : k.val < j.val) : flags j = false :=
    decide_eq_false (fun h => h (coeff_eq_zero_of_natDegree_lt hj))
  rw [firstPassing_reversed flags k hk hzero]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun e => congrArg Fin.val (Fin.rev_injective e), fun e => congrArg Fin.rev (Fin.ext e)⟩

end RelativizedClasses
