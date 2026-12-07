import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelLine.Corr

/-! # Tests selection, line gadgets: the contour variation words

The line record gives the integer side pair `(U, V)`; the core gives the ordered variations of
`(U, V)` at `t = 0, 1`, the correction schedule the start correction; their difference is the
contour variation (`integerPair_variation_correction`, `integerContourLine_variation`). -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-! ## Arithmetic -/

/-- The word of a bit. -/
def bitWord (q : ℕ) (c : Bool) : Word q := if c then 1 else 0

/-- A modular Boolean word has only its low bit possibly set. -/
theorem modularBit_bitWord {q : ℕ} (c : Bool) (i : Fin (2 ^ q)) :
    modularBit (bitWord q c) i = (c && decide (i.val = 0)) := by
  cases c
  · simp [bitWord, modularBit]
  · simp [bitWord, modularBit_one]

/-- Subtracting the Boolean word from a count increased by that bit recovers the original count. -/
theorem natCast_add_toNat_sub_bitWord {q : ℕ} (n : ℕ) (c : Bool) :
    (((n + c.toNat : ℕ) : Word q) - bitWord q c) = (n : Word q) := by
  cases c <;> simp [bitWord]

/-- The core variation of the integer side pair is the contour variation plus the correction. -/
theorem lineVariation_core {p : GaussianScaledPolynomial} {degree : ℕ}
    (hp : p.numerator.natDegree ≤ degree) (a b : GaussianFraction) (t : ℕ) :
    signVariation (orderedSturmSignList
        (((integerContourLine p a b degree).integerComponentNumerator false degree).map
          (Int.castRingHom ℚ))
        (((integerContourLine p a b degree).integerComponentNumerator true degree).map
          (Int.castRingHom ℚ)) (t : ℚ)) =
      rationalContourVariation p.value a.value b.value (t : ℚ) +
        (integerVariationCorrection ((integerContourLine p a b degree).integerComponentNumerator
          false degree)
          ((integerContourLine p a b degree).integerComponentNumerator true degree)
            (t : ℤ)).toNat := by
  have h1 := integerPair_variation_correction
    ((integerContourLine p a b degree).integerComponentNumerator false degree)
    ((integerContourLine p a b degree).integerComponentNumerator true degree) (t : ℤ)
  have h2 := integerContourLine_variation hp a b (t : ℚ)
  simp only [Int.cast_natCast] at h1 h2
  rw [h1]
  congr 1

/-! ## The schedule -/

/-- Block `t` of the subtraction bank: core word `t`, then the correction bit `t`. -/
def varSubRoute (q RC : ℕ) : ℕ → AddressedGate :=
  selBlockRoute (wordSubtractSchedule q).width (wordSubtractSchedule q).literalCount
    (fun t i => if i < 2 ^ q then .copy (t * 2 ^ q + i)
      else if i = 2 ^ q then .copy (RC + t * 2 ^ q) else .constant false)

/-- Word `t` of the output from block `t` of the subtraction bank. -/
def varGatherRoute (q W w : ℕ) : AddressedGate := .copy (w / 2 ^ q * W + w % 2 ^ q)

/-- Run the Sturm core and variation-correction circuit on the same polynomial pair. -/
abbrev varPair (core : ℕ → ℕ → LayerSchedule) (q degree : ℕ) : LayerSchedule :=
  (core q degree).parallelPair (corrSchedule q)

/-- Substitute the rational line and route its integer component pair into the parallel tests. -/
abbrev varStage (core : ℕ → ℕ → LayerSchedule) (q degree : ℕ) : LayerSchedule :=
  (lineRecordSchedule q degree).routeInto (varPair core q degree) AddressedGate.copy

/-- Subtract the endpoint corrections from their corresponding variation words. -/
abbrev varSub (core : ℕ → ℕ → LayerSchedule) (q degree : ℕ) : LayerSchedule :=
  (varStage core q degree).routeInto ((wordSubtractSchedule q).replicate 2)
    (varSubRoute q (core q degree).resultCount)

/-- The contour variation words at `t = 0, 1` of a node record on a segment. -/
abbrev lineVariationSchedule (core : ℕ → ℕ → LayerSchedule) (q degree : ℕ) : LayerSchedule :=
  gateLayer (varSub core q degree) (2 * 2 ^ q) (varGatherRoute q (wordSubtractSchedule q).width)

/-! ## Evaluation -/

/-- The segment variation circuit writes the exact rational contour variation at both endpoints. -/
theorem lineVariationSchedule_eval {core : ℕ → ℕ → LayerSchedule} {budget : ℕ → ℕ → ℕ}
    (hcore : IntegerSturmUnitSchedule core budget) {q degree B : ℕ} (hq : 3 ≤ q)
    (hd : degree < taylorBankHalf q) (hB : B + q + 1 < 2 ^ q) (hbud : budget degree B < 2 ^ q)
    (p : GaussianScaledPolynomial) (a b : GaussianFraction) (hp : p.numerator.natDegree ≤ degree)
    (hU : ∀ j, |((integerContourLine p a b degree).integerComponentNumerator false
      degree).coeff j| ≤
      (2 : ℤ) ^ B)
    (hV : ∀ j, |((integerContourLine p a b degree).integerComponentNumerator true degree).coeff j| ≤
      (2 : ℤ) ^ B)
    (t : Fin 2) (bit : Fin (2 ^ q)) :
    (lineVariationSchedule core q degree).contents (lineTestInputs p a b)
        (lineVariationSchedule core q degree).depth (t.val * 2 ^ q + bit.val) =
      modularBit ((rationalContourVariation p.value a.value b.value (t.val : ℚ) : ℕ) : Word
        q) bit := by
  have hLd := integerContourLine_degree (p := p) a b degree
  have hUd := GaussianScaledPolynomial.integerComponentNumerator_natDegree_le hLd false
  have hVd := GaussianScaledPolynomial.integerComponentNumerator_natDegree_le hLd true
  have hhalf : taylorBankHalf q < 2 ^ q := by
    unfold taylorBankHalf
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hUd' := hUd.trans_lt (hd.trans hhalf)
  have hVd' := hVd.trans_lt (hd.trans hhalf)
  have hsize : degree + 1 ≤ 2 ^ q := by omega
  have hrec : ∀ i : Fin (2 * (2 ^ q * 2 ^ q)),
      (lineRecordSchedule q degree).contents (lineTestInputs p a b) (lineRecordSchedule q
        degree).depth i.val =
        remainderPairBits (q := q) ((integerContourLine p a b degree).integerComponentNumerator
          false degree)
          ((integerContourLine p a b degree).integerComponentNumerator true degree) i :=
    fun i => lineRecordSchedule_components hq hd p a b i
  have hnext : (fun i : Fin (core q degree).literalCount => (AddressedGate.copy i.val).eval
      ((lineRecordSchedule q degree).contents (lineTestInputs p a b) (lineRecordSchedule q
        degree).depth)) =
      fun i => remainderPairBits (q := q)
        ((integerContourLine p a b degree).integerComponentNumerator false degree)
        ((integerContourLine p a b degree).integerComponentNumerator true degree)
        (Fin.cast (hcore.literal q degree) i) :=
    funext fun i => hrec (Fin.cast (hcore.literal q degree) i)
  have hstage : (varStage core q degree).contents (lineTestInputs p a b) (varStage core q
    degree).depth =
      (varPair core q degree).contents (fun i => (AddressedGate.copy i.val).eval
        ((lineRecordSchedule q degree).contents (lineTestInputs p a b) (lineRecordSchedule q
          degree).depth))
        (varPair core q degree).depth :=
    LayerSchedule.routeInto_contents _ _ _ _
  have h' : (corrSchedule q).literalCount = (core q degree).literalCount := (hcore.literal
    q degree).symm
  have hcoreW : ∀ (t : Fin 2) (bit : Fin (2 ^ q)),
      (varStage core q degree).contents (lineTestInputs p a b) (varStage core q degree).depth
          (t.val * 2 ^ q + bit.val) =
        modularBit ((signVariation (orderedSturmSignList
          (((integerContourLine p a b degree).integerComponentNumerator false degree).map
            (Int.castRingHom ℚ))
          (((integerContourLine p a b degree).integerComponentNumerator true degree).map
            (Int.castRingHom ℚ))
          (t.val : ℚ)) : ℕ) : Word q) bit := by
    intro t bit
    have hlt : t.val * 2 ^ q + bit.val < (core q degree).resultCount :=
      (fin2_mul_add_lt t bit.isLt).trans_le (hcore.result q degree)
    rw [hstage, LayerSchedule.parallelPair_left_contents (core q degree) (corrSchedule q) h' _ hlt]
    exact (congrArg (fun f => (core q degree).contents f (core q degree).depth (t.val * 2 ^
      q + bit.val))
      hnext).trans (hcore.eval q degree B _ _ hUd hVd hsize hU hV hbud t bit)
  have hcorrB : ∀ t : Fin 2,
      (varStage core q degree).contents (lineTestInputs p a b) (varStage core q degree).depth
          ((core q degree).resultCount + t.val * 2 ^ q) =
        integerVariationCorrection ((integerContourLine p a b degree).integerComponentNumerator
          false degree)
          ((integerContourLine p a b degree).integerComponentNumerator true degree)
            (t.val : ℤ) := by
    intro t
    have hlt : t.val * 2 ^ q < (corrSchedule q).resultCount := by
      have := fin2_mul_add_lt (q := q) t (Nat.two_pow_pos q)
      change t.val * 2 ^ q < 2 * 2 ^ q
      omega
    rw [hstage, LayerSchedule.parallelPair_right_contents (core q degree) (corrSchedule q) h' _ hlt]
    have hin : ((fun i : Fin (core q degree).literalCount => (AddressedGate.copy i.val).eval
        ((lineRecordSchedule q degree).contents (lineTestInputs p a b) (lineRecordSchedule q
          degree).depth)) ∘
          Fin.cast h') =
        remainderPairBits (q := q) ((integerContourLine p a b degree).integerComponentNumerator
          false degree)
          ((integerContourLine p a b degree).integerComponentNumerator true degree) := by
      funext i
      rw [Function.comp_apply, AddressedGate.eval, Fin.val_cast]
      exact hrec i
    have e := corrSchedule_eval hUd' hVd' hU hV hB t
    exact (congrArg (fun f => (corrSchedule q).contents f (corrSchedule q).depth (t.val * 2 ^ q))
      hin).trans e
  -- the gather layer and the subtraction bank
  have hm : (t.val * 2 ^ q + bit.val) % 2 ^ q = bit.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt bit.isLt]
  have hdv : (t.val * 2 ^ q + bit.val) / 2 ^ q = t.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos q), Nat.div_eq_of_lt bit.isLt,
      Nat.zero_add]
  rw [gateLayer_contents (i := t.val * 2 ^ q + bit.val) _ _ _ _ (fin2_mul_add_lt t bit.isLt),
    varGatherRoute, AddressedGate.eval, hm, hdv,
    LayerSchedule.routeInto_contents (varStage core q degree) ((wordSubtractSchedule
      q).replicate 2)]
  have hbW : bit.val < (wordSubtractSchedule q).width :=
    lt_of_lt_of_le bit.isLt (wordSubtractSchedule q).resultCount_le
  refine (replicate_selBlockRoute (wordSubtractSchedule q)
    (fun t i => if i < 2 ^ q then AddressedGate.copy (t * 2 ^ q + i)
      else if i = 2 ^ q then .copy ((core q degree).resultCount + t * 2 ^ q) else .constant false)
    ((varStage core q degree).contents (lineTestInputs p a b) (varStage core q degree).depth)
    t ⟨bit.val, hbW⟩).trans ?_
  have hops : (fun i : Fin (wordSubtractSchedule q).literalCount =>
      (if i.val < 2 ^ q then AddressedGate.copy (t.val * 2 ^ q + i.val)
        else if i.val = 2 ^ q then .copy ((core q degree).resultCount + t.val * 2 ^ q)
        else .constant false).eval
        ((varStage core q degree).contents (lineTestInputs p a b) (varStage core q degree).depth)) =
      carryInputs (n := 2 ^ q)
        (modularBit ((signVariation (orderedSturmSignList
          (((integerContourLine p a b degree).integerComponentNumerator false degree).map
            (Int.castRingHom ℚ))
          (((integerContourLine p a b degree).integerComponentNumerator true degree).map
            (Int.castRingHom ℚ))
          (t.val : ℚ)) : ℕ) : Word q))
        (modularBit (bitWord q (integerVariationCorrection
          ((integerContourLine p a b degree).integerComponentNumerator false degree)
          ((integerContourLine p a b degree).integerComponentNumerator true degree)
            (t.val : ℤ)))) := by
    funext i
    have hi2 : i.val < 2 * 2 ^ q := i.isLt
    unfold carryInputs
    by_cases hi : i.val < 2 ^ q
    · rw [ite_eq_left hi, dite_eq_left hi, AddressedGate.eval]
      exact hcoreW t ⟨i.val, hi⟩
    · rw [ite_eq_right hi, dite_eq_right hi, modularBit_bitWord]
      by_cases he : i.val = 2 ^ q
      · rw [ite_eq_left he, AddressedGate.eval, hcorrB t]
        simp [he]
      · rw [ite_eq_right he, AddressedGate.eval]
        have : i.val - 2 ^ q ≠ 0 := by omega
        simp [this]
  refine (congrArg (fun f => (wordSubtractSchedule q).contents f (wordSubtractSchedule
    q).depth bit.val)
    hops).trans ?_
  rw [← (wordSubtractSchedule q).eval_eq_contents _ bit, wordSubtractSchedule_eval,
    lineVariation_core hp a b t.val, natCast_add_toNat_sub_bitWord]

end RelativizedClasses
