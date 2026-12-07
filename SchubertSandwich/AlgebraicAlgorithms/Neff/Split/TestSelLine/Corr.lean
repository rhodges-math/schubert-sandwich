import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelLine.CorrectionGates

/-! # Readout of the Sturm start correction -/

namespace RelativizedClasses

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

open Complexity PolynomialSystems Polynomial

/-! ## The bank on a loaded pair -/

section Bank

variable {q : ℕ} {U V : ℤ[X]}

/-- A coefficient index and bit offset give an address within its plane. -/
theorem pair_block_lt {j : ℕ} (hj : j < 2 ^ q) (i : Fin (2 ^ q)) : j * 2 ^ q + i.val < 2 ^
    q * 2 ^ q := by
  have := block_address_lt (⟨j, hj⟩ : Fin (2 ^ q)) i
  exact this

/-- The first flag block tests each coefficient of the first component for nonzero. -/
theorem corrFlags_U (hU : ∀ j, signedWordFits (2 ^ q) (U.coeff j)) {j : ℕ} (hj : j < 2 ^ q) :
    (corrFlags q).contents (remainderPairBits (q := q) U V) (corrFlags q).depth (j * 2 ^ q) =
      decide (U.coeff j ≠ 0) := by
  have h := flagBank_contents (pairSource q) 0 (2 ^ q) q (2 * 2 ^ q) (remainderPairBits (q
    := q) U V)
    ⟨j, by omega⟩
  refine h.trans (decide_exists_word (hU j) fun i => ?_)
  have hlt : j * 2 ^ q + i.val < 2 * (2 ^ q * 2 ^ q) := by have := pair_block_lt hj i; omega
  dsimp only
  rw [Nat.zero_add]
  exact (bitSource_contents _ ⟨j * 2 ^ q + i.val, hlt⟩).trans (pairBits_fst U V hj i.isLt hlt)

/-- The second flag block tests each coefficient of the second component for nonzero. -/
theorem corrFlags_V (hV : ∀ j, signedWordFits (2 ^ q) (V.coeff j)) {j : ℕ} (hj : j < 2 ^ q) :
    (corrFlags q).contents (remainderPairBits (q := q) U V) (corrFlags q).depth ((j + 2 ^
      q) * 2 ^ q) =
      decide (V.coeff j ≠ 0) := by
  have h := flagBank_contents (pairSource q) 0 (2 ^ q) q (2 * 2 ^ q) (remainderPairBits (q
    := q) U V)
    ⟨j + 2 ^ q, by omega⟩
  refine h.trans (decide_exists_word (hV j) fun i => ?_)
  have hlt : 2 ^ q * 2 ^ q + (j * 2 ^ q + i.val) < 2 * (2 ^ q * 2 ^ q) := by
    have := pair_block_lt hj i; omega
  dsimp only
  have e : 0 + ((j + 2 ^ q) * 2 ^ q + i.val) = 2 ^ q * 2 ^ q + (j * 2 ^ q + i.val) := by ring
  rw [e]
  exact (bitSource_contents _ ⟨_, hlt⟩).trans (pairBits_snd U V hj i.isLt hlt)

/-- The suffix block flags a nonzero first-component coefficient at or above the addressed
degree. -/
theorem corrBank_suffix (hU : ∀ j, signedWordFits (2 ^ q) (U.coeff j)) {k : ℕ} (hk : k < 2 ^ q) :
    (corrBank q).contents (remainderPairBits (q := q) U V) (corrBank q).depth (k * 2 ^ q) =
      decide (∃ j : Fin (2 ^ q), k ≤ j.val ∧ U.coeff j ≠ 0) := by
  rw [LayerSchedule.parallelPair_left_contents (corrSuffix q) ((corrFlags q).parallelPair
    (corrOnes q)) rfl _
    (show k * 2 ^ q < 2 ^ q * 2 ^ q from Nat.mul_lt_mul_of_pos_right hk (Nat.two_pow_pos q)),
    LayerSchedule.routeInto_contents]
  have h := replicate_selBlockRoute (balancedDisjunction q)
    (fun k j => if k ≤ j then AddressedGate.copy (j * 2 ^ q) else .constant false)
    ((corrFlags q).contents (remainderPairBits (q := q) U V) (corrFlags q).depth) ⟨k, hk⟩
    ⟨0, Nat.two_pow_pos q⟩
  rw [Nat.add_zero] at h
  refine h.trans ?_
  rw [← (balancedDisjunction q).eval_eq_contents _ ⟨0, Nat.one_pos⟩]
  refine (balancedDisjunction_eval _).trans (decide_eq_decide.mpr (exists_congr fun j => ?_))
  by_cases hkj : k ≤ j.val
  · simp only [hkj, ↓reduceIte, AddressedGate.eval, true_and]
    rw [corrFlags_U hU j.isLt]
    simp
  · simp [hkj, AddressedGate.eval]

/-- The correction bank retains the first component's flags after the suffix flags. -/
theorem corrBank_U (hU : ∀ j, signedWordFits (2 ^ q) (U.coeff j)) {j : ℕ} (hj : j < 2 ^ q) :
    (corrBank q).contents (remainderPairBits (q := q) U V) (corrBank q).depth
      ((corrSuffix q).resultCount + j * 2 ^ q) = decide (U.coeff j ≠ 0) := by
  have h1 : j * 2 ^ q < 2 * 2 ^ q * 2 ^ q := mul_two_pow_lt hj two_pos
  rw [LayerSchedule.parallelPair_right_contents (corrSuffix q) ((corrFlags q).parallelPair
    (corrOnes q)) rfl _
      (Nat.lt_add_right _ h1),
    LayerSchedule.parallelPair_left_contents (corrFlags q) (corrOnes q) rfl _ h1]
  exact corrFlags_U hU hj

/-- The correction bank retains the second component's flags after those of the first. -/
theorem corrBank_V (hV : ∀ j, signedWordFits (2 ^ q) (V.coeff j)) {j : ℕ} (hj : j < 2 ^ q) :
    (corrBank q).contents (remainderPairBits (q := q) U V) (corrBank q).depth
      ((corrSuffix q).resultCount + (j + 2 ^ q) * 2 ^ q) = decide (V.coeff j ≠ 0) := by
  have h1 : (j + 2 ^ q) * 2 ^ q < 2 * 2 ^ q * 2 ^ q :=
    Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos q)
  rw [LayerSchedule.parallelPair_right_contents (corrSuffix q) ((corrFlags q).parallelPair
    (corrOnes q)) rfl _
      (Nat.lt_add_right _ h1),
    LayerSchedule.parallelPair_left_contents (corrFlags q) (corrOnes q) rfl _ h1]
  exact corrFlags_V hV hj

/-- In the final block, each flag detects a nonzero evaluation of its polynomial at one. -/
theorem corrBank_one {B : ℕ} (hB : B + q + 1 < 2 ^ q) {t : ℕ} (ht : t < 2) (X : ℤ[X])
    (hXd : X.natDegree < 2 ^ q) (hX : ∀ j, |X.coeff j| ≤ (2 : ℤ) ^ B)
    (hread : ∀ b i : Fin (2 ^ q),
      (pairSource q).contents (remainderPairBits (q := q) U V) 0
          (t * (2 ^ q * 2 ^ q) + (b.val * 2 ^ q + i.val)) =
        modularBit ((X.coeff b.val : ℤ) : Word q) i) :
    (corrBank q).contents (remainderPairBits (q := q) U V) (corrBank q).depth
      ((corrSuffix q).resultCount + ((corrFlags q).resultCount + t * 2 ^ q)) =
        decide (X.eval 1 ≠ 0) := by
  have ht2 : t * 2 ^ q < 2 * 2 ^ q := by
    have := fin2_mul_add_lt (q := q) ⟨t, ht⟩ (Nat.two_pow_pos q); simp only at this; omega
  rw [LayerSchedule.parallelPair_right_contents (corrSuffix q) ((corrFlags q).parallelPair
    (corrOnes q)) rfl _
      (Nat.add_lt_add_left ht2 _),
    LayerSchedule.parallelPair_right_contents (corrFlags q) (corrOnes q) rfl _ ht2]
  have hfit : signedWordFits (2 ^ q) (X.eval 1) :=
    signedWordFits_of_abs_le (bound := B + q) hB (abs_eval_one_le hXd hX)
  refine (flagBank_contents (corrSums q) 0 (wordSumSchedule q).width q 2 _ ⟨t, ht⟩).trans
    (decide_exists_word hfit fun i => ?_)
  show (corrSums q).contents (remainderPairBits (q := q) U V) (corrSums q).depth
    (0 + (t * (wordSumSchedule q).width + i.val)) = _
  rw [Nat.zero_add, LayerSchedule.routeInto_contents]
  have hiW : i.val < (wordSumSchedule q).width := lt_of_lt_of_le i.isLt (wordSumSchedule
    q).resultCount_le
  have h2 := replicate_selBlockRoute (wordSumSchedule q)
    (fun t w => selWordSumRoute q (fun b i => .copy (t * (2 ^ q * 2 ^ q) + (b * 2 ^ q + i))) w)
    ((pairSource q).contents (remainderPairBits (q := q) U V) (pairSource q).depth) ⟨t,
      ht⟩ ⟨i.val, hiW⟩
  refine h2.trans ?_
  refine (selWordSum_routed (fun b i => AddressedGate.copy (t * (2 ^ q * 2 ^ q) + (b * 2 ^ q + i)))
    ((pairSource q).contents (remainderPairBits (q := q) U V) (pairSource q).depth)
    (fun b => ((X.coeff b : ℤ) : Word q)) (fun b i => hread b i) i).trans ?_
  rw [← coeff_sum_eq_eval_one hXd, Int.cast_sum]

/-- The first coefficient plane gives the first polynomial's modular word bits. -/
theorem corrRead_U (b i : Fin (2 ^ q)) :
    (pairSource q).contents (remainderPairBits (q := q) U V) 0
        (0 * (2 ^ q * 2 ^ q) + (b.val * 2 ^ q + i.val)) =
      modularBit ((U.coeff b.val : ℤ) : Word q) i := by
  have hlt : b.val * 2 ^ q + i.val < 2 * (2 ^ q * 2 ^ q) := by have := pair_block_lt b.isLt i; omega
  rw [Nat.zero_mul, Nat.zero_add]
  exact (bitSource_contents _ ⟨_, hlt⟩).trans (pairBits_fst U V b.isLt i.isLt hlt)

/-- The second coefficient plane gives the second polynomial's modular word bits. -/
theorem corrRead_V (b i : Fin (2 ^ q)) :
    (pairSource q).contents (remainderPairBits (q := q) U V) 0
        (1 * (2 ^ q * 2 ^ q) + (b.val * 2 ^ q + i.val)) =
      modularBit ((V.coeff b.val : ℤ) : Word q) i := by
  have hlt : 2 ^ q * 2 ^ q + (b.val * 2 ^ q + i.val) < 2 * (2 ^ q * 2 ^ q) := by
    have := pair_block_lt b.isLt i; omega
  rw [Nat.one_mul]
  exact (bitSource_contents _ ⟨_, hlt⟩).trans (pairBits_snd U V b.isLt i.isLt hlt)

/-- The correction bits. -/
theorem corrSchedule_eval {B : ℕ} (hUd : U.natDegree < 2 ^ q) (hVd : V.natDegree < 2 ^ q)
    (hU : ∀ j, |U.coeff j| ≤ (2 : ℤ) ^ B) (hV : ∀ j, |V.coeff j| ≤ (2 : ℤ) ^ B)
    (hB : B + q + 1 < 2 ^ q) (t : Fin 2) :
    (corrSchedule q).contents (remainderPairBits (q := q) U V) (corrSchedule q).depth
      (t.val * 2 ^ q) =
      integerVariationCorrection U V (t.val : ℤ) := by
  have hUf : ∀ j, signedWordFits (2 ^ q) (U.coeff j) := fun j =>
    signedWordFits_of_abs_le (bound := B) (by omega) (hU j)
  have hVf : ∀ j, signedWordFits (2 ^ q) (V.coeff j) := fun j =>
    signedWordFits_of_abs_le (bound := B) (by omega) (hV j)
  refine (corrTail_contents (corrBank q) q _ _ (remainderPairBits (q := q) U V) t).trans ?_
  have sK : ∀ k : Fin (2 ^ q), (corrBank q).contents (remainderPairBits (q := q) U V)
    (corrBank q).depth
      (k.val * 2 ^ q) = decide (∃ j : Fin (2 ^ q), k.val ≤ j.val ∧ U.coeff j ≠ 0) :=
    fun k => corrBank_suffix hUf k.isLt
  have vK : ∀ k : Fin (2 ^ q), (corrBank q).contents (remainderPairBits (q := q) U V)
    (corrBank q).depth
      ((corrSuffix q).resultCount + (k.val + 2 ^ q) * 2 ^ q) = decide (V.coeff k ≠ 0) :=
    fun k => corrBank_V hVf k.isLt
  rw [corrBank_suffix hUf (Nat.two_pow_pos q), corrBank_U hUf (Nat.two_pow_pos q),
    corrBank_V hVf (Nat.two_pow_pos q),
    corrBank_one hB (t := 0) two_pos U hUd hU corrRead_U,
    corrBank_one hB (t := 1) one_lt_two V hVd hV corrRead_V]
  unfold integerVariationCorrection
  apply decide_eq_decide.mpr
  refine Iff.trans ?_ (correction_iff hUd hVd _)
  refine exists_congr fun k => ?_
  rw [sK k, vK k]
  rcases t with ⟨_ | _ | t, ht⟩
  · simp [coeff_zero_eq_eval_zero]
  · simp
  · omega

end Bank

end RelativizedClasses
