import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelLine.SegmentTestSchedule

/-! # The exact segment test from the computed variation -/

namespace RelativizedClasses

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

open Complexity PolynomialSystems Polynomial

/-! ## The comparison, the two value tests -/

section Tests

variable {core : ℕ → ℕ → LayerSchedule} {budget : ℕ → ℕ → ℕ}

/-- The comparison sign bit detects a drop in variation from zero to one. -/
theorem avoidCmp_top (hcore : IntegerSturmUnitSchedule core budget) {q degree bits : ℕ}
    {G : ℤ[X]} (hGd : G.natDegree ≤ degree) (hsize : degree + 2 ≤ 2 ^ q) (hq : 1 < 2 ^ q)
    (hq1 : q + 1 < 2 ^ q)
    (hG : ∀ j, |G.coeff j| ≤ (2 : ℤ) ^ bits) (hG' : ∀ j, |(derivative G).coeff j| ≤ (2 : ℤ) ^ bits)
    (hbud : budget degree bits < 2 ^ q) :
    (avoidCmp core q degree).contents (planeBits q G) (avoidCmp core q degree).depth (2 ^ q - 1) =
      decide (((signVariation (orderedSturmSignList (G.map (Int.castRingHom ℚ))
          ((G.map (Int.castRingHom ℚ)).derivative) 1) : ℕ) : ℤ) -
        ((signVariation (orderedSturmSignList (G.map (Int.castRingHom ℚ))
          ((G.map (Int.castRingHom ℚ)).derivative) 0) : ℕ) : ℤ) < 0) := by
  have w1 : ∀ bit : Fin (2 ^ q),
      (avoidCore core q degree).contents (planeBits q G) (avoidCore core q degree).depth
        (2 ^ q + bit.val) =
        modularBit ((signVariation (orderedSturmSignList (G.map (Int.castRingHom ℚ))
          ((G.map (Int.castRingHom ℚ)).derivative) 1) : ℕ) : Word q) bit := by
    intro bit
    have h := avoidCore_word hcore hGd (by omega) hq hG hG' hbud (1 : Fin 2) bit
    rw [show ((1 : Fin 2).val : ℚ) = 1 by simp,
      show (1 : Fin 2).val * 2 ^ q + bit.val = 2 ^ q + bit.val by simp] at h
    exact h
  have w0 : ∀ bit : Fin (2 ^ q),
      (avoidCore core q degree).contents (planeBits q G) (avoidCore core q degree).depth bit.val =
        modularBit ((signVariation (orderedSturmSignList (G.map (Int.castRingHom ℚ))
          ((G.map (Int.castRingHom ℚ)).derivative) 0) : ℕ) : Word q) bit := by
    intro bit
    have h := avoidCore_word hcore hGd (by omega) hq hG hG' hbud (0 : Fin 2) bit
    rw [show ((0 : Fin 2).val : ℚ) = 0 by simp,
      show (0 : Fin 2).val * 2 ^ q + bit.val = bit.val by simp] at h
    exact h
  rw [LayerSchedule.routeInto_contents (avoidCore core q degree) (wordSubtractSchedule q)]
  have hin : (fun i : Fin (wordSubtractSchedule q).literalCount => (avoidCmpRoute q i.val).eval
      ((avoidCore core q degree).contents (planeBits q G) (avoidCore core q degree).depth)) =
      carryInputs (n := 2 ^ q)
        (modularBit ((signVariation (orderedSturmSignList (G.map (Int.castRingHom ℚ))
          ((G.map (Int.castRingHom ℚ)).derivative) 1) : ℕ) : Word q))
        (modularBit ((signVariation (orderedSturmSignList (G.map (Int.castRingHom ℚ))
          ((G.map (Int.castRingHom ℚ)).derivative) 0) : ℕ) : Word q)) := by
    funext i
    have hi2 : i.val < 2 * 2 ^ q := i.isLt
    unfold avoidCmpRoute carryInputs
    by_cases hi : i.val < 2 ^ q
    · rw [ite_eq_left hi, dite_eq_left hi, AddressedGate.eval]
      exact w1 ⟨i.val, hi⟩
    · rw [ite_eq_right hi, dite_eq_right hi, AddressedGate.eval]
      exact w0 ⟨i.val - 2 ^ q, by omega⟩
  have htop : 2 ^ q - 1 < 2 ^ q := Nat.sub_lt (Nat.two_pow_pos q) one_pos
  refine (congrArg (fun f => (wordSubtractSchedule q).contents f (wordSubtractSchedule q).depth
    (2 ^ q - 1))
    hin).trans ?_
  rw [← (wordSubtractSchedule q).eval_eq_contents _ ⟨2 ^ q - 1, htop⟩, wordSubtractSchedule_eval]
  have hle : ∀ t : ℚ, signVariation (orderedSturmSignList (G.map (Int.castRingHom ℚ))
      ((G.map (Int.castRingHom ℚ)).derivative) t) ≤ 2 ^ q := by
    intro t
    refine (orderedSturm_variation_le _ _ t).trans ?_
    have : ((G.map (Int.castRingHom ℚ)).derivative).natDegree ≤ degree :=
      ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans (natDegree_map_le.trans hGd)
    omega
  have h1 := hle 1
  have h0 := hle 0
  have hfit : signedWordFits (2 ^ q) (((signVariation (orderedSturmSignList (G.map
    (Int.castRingHom ℚ))
          ((G.map (Int.castRingHom ℚ)).derivative) 1) : ℕ) : ℤ) -
        ((signVariation (orderedSturmSignList (G.map (Int.castRingHom ℚ))
          ((G.map (Int.castRingHom ℚ)).derivative) 0) : ℕ) : ℤ)) := by
    refine signedWordFits_of_abs_le (bound := q) hq1 (abs_le.mpr ⟨?_, ?_⟩)
    · have : ((2 ^ q : ℕ) : ℤ) = (2 : ℤ) ^ q := by push_cast; rfl
      omega
    · have : ((2 ^ q : ℕ) : ℤ) = (2 : ℤ) ^ q := by push_cast; rfl
      omega
  have hs := modularBit_sign_width (Nat.two_pow_pos q) hfit
  push_cast at hs
  exact hs

/-- The first endpoint test decides whether the constant coefficient is nonzero. -/
theorem avoidZ0_eval {q bits : ℕ} {G : ℤ[X]} (hG : ∀ j, |G.coeff j| ≤ (2 : ℤ) ^ bits)
    (hw : bits + 1 < 2 ^ q) :
    (avoidZ0 q).contents (planeBits q G) (avoidZ0 q).depth 0 = decide (G.coeff 0 ≠ 0) := by
  rw [orWord_contents]
  refine decide_exists_word (signedWordFits_of_abs_le (bound := bits) hw (hG 0)) fun i => ?_
  have h := planeBits_block G (Nat.two_pow_pos q) i.isLt
    (block_address_lt (⟨0, Nat.two_pow_pos q⟩ : Fin (2 ^ q)) i : 0 * 2 ^ q + i.val < 2 ^ q * 2 ^ q)
  simp only [Nat.zero_mul, Nat.zero_add] at h
  rw [Nat.zero_add]
  exact (bitSource_contents _ ⟨i.val, _⟩).trans h

/-- The second endpoint test decides whether the polynomial is nonzero at one. -/
theorem avoidZ1_eval {q bits : ℕ} {G : ℤ[X]} (hGd : G.natDegree < 2 ^ q)
    (hG : ∀ j, |G.coeff j| ≤ (2 : ℤ) ^ bits) (hw : bits + q + 1 < 2 ^ q) :
    (avoidZ1 q).contents (planeBits q G) (avoidZ1 q).depth 0 = decide (G.eval 1 ≠ 0) := by
  rw [orWord_contents]
  refine decide_exists_word (signedWordFits_of_abs_le (bound := bits + q) hw (abs_eval_one_le
    hGd hG))
    fun i => ?_
  rw [Nat.zero_add, LayerSchedule.routeInto_contents]
  refine (selWordSum_routed (fun b i => AddressedGate.copy (b * 2 ^ q + i))
    ((bitSource (2 ^ q * 2 ^ q)).contents (planeBits q G) 0) (fun b => ((G.coeff b : ℤ) : Word q))
    (fun b i => ?_) i).trans ?_
  · rw [AddressedGate.eval]
    exact (bitSource_contents _ ⟨_, block_address_lt b i⟩).trans (planeBits_block G b.isLt i.isLt _)
  · rw [← coeff_sum_eq_eval_one hGd, Int.cast_sum]

/-- The conjunction and negation gates implement the three-part Boolean predicate. -/
theorem decide_and_and_not (A B C : Prop) [Decidable A] [Decidable B] [Decidable C] :
    ((decide A && decide B) && !decide C) = decide (A ∧ B ∧ ¬ C) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> simp [hA, hB, hC]

/-- The segment test on a loaded pair. -/
theorem avoidTest_eval (hcore : IntegerSturmUnitSchedule core budget) {q degree B : ℕ} (hq : 3 ≤ q)
    (hd : degree < taylorBankHalf q) (hq1 : q + 1 < 2 ^ q)
    (hfit : remainderDeterminantBits (2 * degree) B + 1 < 2 ^ q) (hB : B + 1 < 2 ^ q)
    (hB2 : remainderNumeratorBits (2 * degree) B + q + 1 < 2 ^ q)
    (hbud : budget degree (remainderNumeratorBits (2 * degree) B + (degree + 1) * (degree +
      1)) < 2 ^ q)
    {U V : ℤ[X]} (hUd : U.natDegree ≤ degree) (hVd : V.natDegree ≤ degree)
    (hU : ∀ j, |U.coeff j| ≤ (2 : ℤ) ^ B) (hV : ∀ j, |V.coeff j| ≤ (2 : ℤ) ^ B) :
    (avoidTest core q degree).contents (remainderPairBits (q := q) U V) (avoidTest core q
      degree).depth 0 =
      decide ((avoidPoly U V (2 * degree)).eval 0 ≠ 0 ∧ (avoidPoly U V (2 * degree)).eval 1 ≠ 0 ∧
        signVariation (orderedSturmSignList ((avoidPoly U V (2 * degree)).map (Int.castRingHom ℚ))
            ((avoidPoly U V (2 * degree)).map (Int.castRingHom ℚ)).derivative 0) -
          signVariation (orderedSturmSignList ((avoidPoly U V (2 * degree)).map (Int.castRingHom ℚ))
            ((avoidPoly U V (2 * degree)).map (Int.castRingHom ℚ)).derivative 1) = 0) := by
  have hhalf : 2 * taylorBankHalf q = 2 ^ q := by
    unfold taylorBankHalf
    rw [← pow_succ']
    congr 1
    omega
  have hs : U.natDegree + V.natDegree ≤ 2 * degree := by omega
  have hGd : (avoidPoly U V (2 * degree)).natDegree ≤ degree := avoidPoly_natDegree_le hs hUd hVd
  have hG2 := avoidPoly_coeff_bound hs hU hV
  have hG3 : ∀ j, |(avoidPoly U V (2 * degree)).coeff j| ≤
      (2 : ℤ) ^ (remainderNumeratorBits (2 * degree) B + (degree + 1) * (degree + 1)) :=
    fun j => (hG2 j).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
  have hG3' : ∀ j, |(derivative (avoidPoly U V (2 * degree))).coeff j| ≤
      (2 : ℤ) ^ (remainderNumeratorBits (2 * degree) B + (degree + 1) * (degree + 1)) := by
    intro j
    have h := integer_iteratedDerivative_coeff_bound (degree := degree + 1)
      (hGd.trans (Nat.le_succ _)) hG2 1 j (by omega)
    rwa [Function.iterate_one] at h
  have hplane : (fun i : Fin (avoidBank core q degree).literalCount => (AddressedGate.copy
    i.val).eval
      ((avoidGcdSchedule q (2 * degree)).contents (remainderPairBits (q := q) U V)
        (avoidGcdSchedule q (2 * degree)).depth)) = planeBits q (avoidPoly U V (2 * degree)) := by
    funext i
    rw [AddressedGate.eval]
    have hi : i.val < 2 ^ q * 2 ^ q := i.isLt
    have h := avoidGcdSchedule_eval (Nat.lt_of_lt_of_le (by norm_num) hq) (by omega) hfit
      hB hs hU hV
      ⟨i.val / 2 ^ q, Nat.div_lt_of_lt_mul hi⟩ ⟨i.val % 2 ^ q, Nat.mod_lt _ (Nat.two_pow_pos q)⟩
    rw [Fin.val_mk, Fin.val_mk, Nat.div_add_mod'] at h
    refine h.trans ?_
    unfold planeBits polynomialPrefixBits
    rw [coeff_map]
    rfl
  have hbank : ((avoidGcdSchedule q (2 * degree)).routeInto (avoidBank core q degree)
      AddressedGate.copy).contents (remainderPairBits (q := q) U V)
      ((avoidGcdSchedule q (2 * degree)).routeInto (avoidBank core q degree)
        AddressedGate.copy).depth =
      (avoidBank core q degree).contents (planeBits q (avoidPoly U V (2 * degree)))
        (avoidBank core q degree).depth := by
    rw [LayerSchedule.routeInto_contents, hplane]
  have hcmp : 2 ^ q - 1 < (avoidCmp core q degree).resultCount :=
    Nat.sub_lt (Nat.two_pow_pos q) one_pos
  -- the final gates
  rw [gateLayer_contents (i := 0) _ _ _ _ one_pos, AddressedGate.eval,
    gateLayer_contents (i := 0) _ _ _ _ two_pos, gateLayer_contents (i := 1) _ _ _ _ one_lt_two,
    avoidGate1, avoidGate1, ite_eq_left rfl, ite_eq_right one_ne_zero, AddressedGate.eval,
    AddressedGate.eval, hbank,
    LayerSchedule.parallelPair_left_contents (avoidCmp core q degree)
      ((avoidZ0 q).parallelPair (avoidZ1 q)) rfl _ hcmp,
    LayerSchedule.parallelPair_right_contents (avoidCmp core q degree)
      ((avoidZ0 q).parallelPair (avoidZ1 q)) rfl _ (i := 0) (by norm_num),
    LayerSchedule.parallelPair_left_contents (avoidZ0 q) (avoidZ1 q) rfl _ (i := 0) one_pos]
  have hz1 : ((avoidZ0 q).parallelPair (avoidZ1 q)).contents
      (planeBits q (avoidPoly U V (2 * degree)) ∘ Fin.cast rfl)
      ((avoidZ0 q).parallelPair (avoidZ1 q)).depth 1 =
      (avoidZ1 q).contents (planeBits q (avoidPoly U V (2 * degree)) ∘ Fin.cast rfl ∘ Fin.cast rfl)
        (avoidZ1 q).depth 0 :=
    LayerSchedule.parallelPair_right_contents (avoidZ0 q) (avoidZ1 q) rfl _ (i := 0) one_pos
  have hz1' : (avoidBank core q degree).contents (planeBits q (avoidPoly U V (2 * degree)))
      (avoidBank core q degree).depth ((avoidCmp core q degree).resultCount + 1) =
      ((avoidZ0 q).parallelPair (avoidZ1 q)).contents
        (planeBits q (avoidPoly U V (2 * degree)) ∘ Fin.cast rfl)
        ((avoidZ0 q).parallelPair (avoidZ1 q)).depth 1 :=
    LayerSchedule.parallelPair_right_contents (avoidCmp core q degree)
      ((avoidZ0 q).parallelPair (avoidZ1 q)) rfl _ (i := 1) (by norm_num)
  rw [hz1', hz1]
  have e0 := avoidZ0_eval (q := q) hG2 (by omega)
  have e1 := avoidZ1_eval (q := q) (hGd.trans_lt (by omega)) hG2 hB2
  have ec := avoidCmp_top hcore (q := q) hGd (by omega) (by omega) hq1 hG3 hG3' hbud
  refine (congrArg₂ (fun x y => (x && y) && !((avoidCmp core q degree).contents
    (planeBits q (avoidPoly U V (2 * degree))) (avoidCmp core q degree).depth (2 ^ q - 1)))
      e0 e1).trans ?_
  rw [ec, decide_and_and_not, coeff_zero_eq_eval_zero]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, h1, by omega⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, h1, by omega⟩

end Tests

/-! ## The gadget -/

/-- The line circuit decides whether the closed rational contour segment avoids the roots. -/
theorem lineAvoidSchedule_eval {core : ℕ → ℕ → LayerSchedule} {budget : ℕ → ℕ → ℕ}
    (hcore : IntegerSturmUnitSchedule core budget) {q degree B : ℕ} (hq : 3 ≤ q)
    (hd : degree < taylorBankHalf q) (hq1 : q + 1 < 2 ^ q)
    (hfit : remainderDeterminantBits (2 * degree) B + 1 < 2 ^ q) (hB : B + 1 < 2 ^ q)
    (hB2 : remainderNumeratorBits (2 * degree) B + q + 1 < 2 ^ q)
    (hbud : budget degree (remainderNumeratorBits (2 * degree) B + (degree + 1) * (degree +
      1)) < 2 ^ q)
    (p : GaussianScaledPolynomial) (a b : GaussianFraction) (hp : p.numerator.natDegree ≤ degree)
    (hU : ∀ j, |((integerContourLine p a b degree).integerComponentNumerator false
      degree).coeff j| ≤
      (2 : ℤ) ^ B)
    (hV : ∀ j, |((integerContourLine p a b degree).integerComponentNumerator true degree).coeff j| ≤
      (2 : ℤ) ^ B) :
    (lineAvoidSchedule core q degree).contents (lineTestInputs p a b)
        (lineAvoidSchedule core q degree).depth 0 = rationalLineAvoidsRoots p.value a.value
          b.value := by
  have hLd := integerContourLine_degree (p := p) a b degree
  have hUd := GaussianScaledPolynomial.integerComponentNumerator_natDegree_le hLd false
  have hVd := GaussianScaledPolynomial.integerComponentNumerator_natDegree_le hLd true
  have hin : (fun i : Fin (avoidTest core q degree).literalCount => (AddressedGate.copy i.val).eval
      ((lineRecordSchedule q degree).contents (lineTestInputs p a b) (lineRecordSchedule q
        degree).depth)) =
      remainderPairBits (q := q) ((integerContourLine p a b degree).integerComponentNumerator
        false degree)
        ((integerContourLine p a b degree).integerComponentNumerator true degree) := by
    funext i
    rw [AddressedGate.eval]
    exact lineRecordSchedule_components hq hd p a b i
  have hc : (lineAvoidSchedule core q degree).contents (lineTestInputs p a b)
      (lineAvoidSchedule core q degree).depth =
      (avoidTest core q degree).contents (fun i : Fin (avoidTest core q degree).literalCount =>
        (AddressedGate.copy i.val).eval ((lineRecordSchedule q degree).contents
          (lineTestInputs p a b)
          (lineRecordSchedule q degree).depth)) (avoidTest core q degree).depth :=
    LayerSchedule.routeInto_contents _ _ _ _
  rw [hc, hin, avoidTest_eval hcore hq hd hq1 hfit hB hB2 hbud hUd hVd hU hV,
    rationalLineAvoidsRoots_integer hp a b _ (avoidPoly_normalize (size := 2 * degree)
      ((integerContourLine p a b degree).integerComponentNumerator false degree)
      ((integerContourLine p a b degree).integerComponentNumerator true degree) (by omega))]

end RelativizedClasses
