import SchubertSandwich.Paper.ConditionalShiftMeshWords
import SchubertSandwich.Paper.ConditionalShiftCube
import SchubertSandwich.Encodings.FixedFields
import SchubertSandwich.ConditionalCounting.IntegerWireLists
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.BoundedUnaryAddress

/-! # Fixed-width certificates and dyadic coordinates for the shifted cubes -/

noncomputable section

namespace Sandwich

open Complexity Encodings LinearProgramming RelativizedClasses ConditionalCounting

/-- The witness has one shift field and one mesh field per coordinate. -/
def shiftedCubeWitnessLength (d p : ℕ) : ℕ := shiftedGridBits d + d * p

/-- The witness length is polynomial-time in unary. -/
theorem shiftedCubeWitnessLength_unary {D P : List Bool → ℕ} (hD : UnaryFn D) (hP : UnaryFn P) :
    UnaryFn fun x => shiftedCubeWitnessLength (D x) (P x) :=
  (shiftedGridBits_unary hD).add (hD.mul hP)

/-- Decode the shift field, followed by the little-endian interval fields. -/
def shiftedCubeFromWitness (d p : ℕ) (bits : List Bool) :
    ShiftedCubeIndex d p (shiftedGridCount d) :=
  let s := shiftedGridBits d
  ⟨(fixedFields s 1 bits 0).cast rfl, fixedFields p d (bits.drop s)⟩

/-- Encode the shift and each interval of a cube in their fixed-width fields. -/
def ShiftedCubeIndex.witnessCode {d p : ℕ} (Q : ShiftedCubeIndex d p (shiftedGridCount d)) :
    List Bool :=
  fixedFieldsBits (shiftedGridBits d) 1 (fun _ => Q.shift.cast rfl) ++
    fixedFieldsBits p d Q.intervals

/-- Every cube is represented by a witness of the prescribed length. -/
theorem ShiftedCubeIndex.length_witnessCode {d p : ℕ}
    (Q : ShiftedCubeIndex d p (shiftedGridCount d)) :
    Q.witnessCode.length = shiftedCubeWitnessLength d p := by
  simp [ShiftedCubeIndex.witnessCode, shiftedCubeWitnessLength, length_fixedFieldsBits]

/-- Decoding the canonical string returns precisely the original cube. -/
theorem shiftedCubeFromWitness_code {d p : ℕ}
    (Q : ShiftedCubeIndex d p (shiftedGridCount d)) :
    shiftedCubeFromWitness d p Q.witnessCode = Q := by
  let s := shiftedGridBits d
  let k : Fin 1 → Fin (2 ^ s) := fun _ => Q.shift.cast rfl
  let front := fixedFieldsBits s 1 k
  let rest := fixedFieldsBits p d Q.intervals
  have hprefix : front.length = 1 * s := length_fixedFieldsBits _ _ _
  have hdrop : (front ++ rest).drop s = rest := List.drop_left' (by simpa using hprefix)
  change ⟨(fixedFields s 1 (front ++ rest) 0).cast rfl,
    fixedFields p d ((front ++ rest).drop s)⟩ = Q
  rw [fixedFields_append s 1 front rest hprefix, hdrop]
  simp only [front, rest, fixedFields_fixedFieldsBits, k, Fin.cast_refl]
  cases Q
  rfl

/-- An exact-length string is the canonical code of its decoded cube. -/
theorem shiftedCubeWitness_code_decode {d p : ℕ} {bits : List Bool}
    (hlen : bits.length = shiftedCubeWitnessLength d p) :
    (shiftedCubeFromWitness d p bits).witnessCode = bits := by
  let s := shiftedGridBits d
  let front := bits.take s
  let rest := bits.drop s
  have hs : bits.length = s + d * p := hlen
  have hf : front.length = 1 * s := by simp [front, List.length_take, hs]
  have hr : rest.length = d * p := by simp [rest, List.length_drop, hs]
  have hjoin : front ++ rest = bits := List.take_append_drop _ _
  have hfields : fixedFields s 1 bits = fixedFields s 1 front :=
    hjoin ▸ fixedFields_append s 1 front rest hf
  have hsingle : (fun _ : Fin 1 => fixedFields s 1 front 0) = fixedFields s 1 front :=
    funext fun i => congrArg _ (Fin.eq_zero i).symm
  change fixedFieldsBits s 1 (fun _ => fixedFields s 1 bits 0) ++
    fixedFieldsBits p d (fixedFields p d rest) = bits
  rw [hfields, hsingle, fixedFieldsBits_fixedFields _ _ _ hf,
    fixedFieldsBits_fixedFields _ _ _ hr]
  exact hjoin

/-- Serialize a shift and the low bits of each interval's integer word. -/
def shiftedCubeWitnessOfFields (d p k : ℕ) (interval : ℕ → ℤ) : List Bool :=
  Nat.toBitsLE (shiftedGridBits d) k ++ (List.range d).flatMap fun i => word p (interval i)

/-- The field serializer writes the canonical witness of a bounded cube. -/
theorem ShiftedCubeIndex.witnessCode_eq_ofFields {d p : ℕ}
    (Q : ShiftedCubeIndex d p (shiftedGridCount d)) {interval : ℕ → ℤ}
    (hinterval : ∀ i : Fin d, interval i.val = ((Q.intervals i).val : ℤ)) :
    Q.witnessCode = shiftedCubeWitnessOfFields d p Q.shift.val interval := by
  unfold ShiftedCubeIndex.witnessCode shiftedCubeWitnessOfFields fixedFieldsBits
  simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, Nat.zero_lt_one,
    dite_true, List.append_nil]
  congr 1
  apply List.flatMap_congr
  intro i hi
  have h := List.mem_range.mp hi
  rw [dite_eq_left h, hinterval ⟨i, h⟩, word_natCast]

/-- Serializing unsigned interval fields is polynomial time in their binary representations. -/
theorem shiftedCubeWitnessOfFields_mem_FP {D P K : List Bool → ℕ}
    {interval : List Bool → ℕ → ℤ} (hD : UnaryFn D) (hK : UnaryFn K)
    (hinterval : WordFn (fun y => P (pairFst y))
      (fun y => interval (pairFst y) (pairSnd y).length)) :
    (fun x => shiftedCubeWitnessOfFields (D x) (P x) (K x) (interval x)) ∈ FP :=
  Cobham.appendFn_mem_FP (toBitsLE_mem_FP (shiftedGridBits_unary hD) hK)
    (flatMap_range_mem_FP' hD hinterval)

/-- The integer guard rejects a nonzero shift at any last radial interval. -/
def validShiftedCubeWitness (d p radials : ℕ) (bits : List Bool) : Prop :=
  let s := shiftedGridBits d
  bits.length = shiftedCubeWitnessLength d p ∧
    (fixedFieldValue s bits 0 = 0 ∨
      ∀ i < d, i < radials → fixedFieldValue p (bits.drop s) i + 1 < 2 ^ p)

private theorem shiftedRadialGuard_iff {d p : ℕ} (Q : ShiftedCubeIndex d p (shiftedGridCount d))
    (radials : ℕ) :
    (Q.shift.val = 0 ∨ ∀ i : Fin d, i.val < radials → (Q.intervals i).val + 1 < 2 ^ p) ↔
      Q.RadialsFit radials := by
  let h := targetRadix p
  let m : ℝ := shiftedGridCount d
  let k : ℝ := Q.shift.val
  have hh : 0 < h := targetRadix_pos p
  have hm : 0 < m := by dsimp [m, shiftedGridCount]; positivity
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hklt : k < m := by
    dsimp only [k, m]
    exact_mod_cast Q.shift.isLt
  have hunit : (2 : ℝ) ^ p * h = 1 := by
    simp only [h, targetRadix, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ p ≠ 0)]
  have left (i : Fin d) : Q.left i = (((Q.intervals i).val : ℝ) + k / m) * h := by
    simp [ShiftedCubeIndex.left, shiftedIntervalLeft, h, k, m]
  have right (i : Fin d) : Q.left i + h ≤ 1 ↔
      ((Q.intervals i).val : ℝ) + 1 + k / m ≤ (2 : ℝ) ^ p := by
    have he : Q.left i + h = (((Q.intervals i).val : ℝ) + 1 + k / m) * h := by
      rw [left]
      ring
    calc
      _ ↔ (((Q.intervals i).val : ℝ) + 1 + k / m) * h ≤ (2 : ℝ) ^ p * h := by rw [he, hunit]
      _ ↔ _ := mul_le_mul_iff_of_pos_right hh
  constructor
  · intro good i hi
    refine ⟨?_, (right i).mpr ?_⟩
    · rw [left]
      positivity
    · rcases good with hzero | hproper
      · have hz : k = 0 := by simp [k, hzero]
        rw [hz, zero_div, add_zero]
        exact_mod_cast Nat.succ_le_of_lt (Q.intervals i).isLt
      · have hgap : ((Q.intervals i).val : ℝ) + 2 ≤ (2 : ℝ) ^ p := by
          exact_mod_cast Nat.succ_le_of_lt (hproper i hi)
        linarith only [hgap, (div_lt_one hm).mpr hklt]
  · intro fit
    by_cases hzero : Q.shift.val = 0
    · exact Or.inl hzero
    right
    intro i hi
    by_contra! hlast
    have hgap : (2 : ℝ) ^ p ≤ ((Q.intervals i).val : ℝ) + 1 := by exact_mod_cast hlast
    have hkpos : 0 < k := by
      dsimp only [k]
      exact_mod_cast Nat.pos_of_ne_zero hzero
    have hbound := (right i).mp (fit i hi).2
    linarith only [hgap, hbound, div_pos hkpos hm]

/-- The integer guard is exactly the geometric radial constraint and the length check. -/
theorem shiftedCubeWitnessValid_iff (d p radials : ℕ) (bits : List Bool) :
    validShiftedCubeWitness d p radials bits ↔ bits.length = shiftedCubeWitnessLength d p ∧
      (shiftedCubeFromWitness d p bits).RadialsFit radials := by
  rw [← shiftedRadialGuard_iff]
  apply and_congr_right
  intro _
  apply or_congr Iff.rfl
  exact ⟨fun h i hi => h i i.isLt hi, fun h i hi hiR => h ⟨i, hi⟩ hiR⟩

private theorem fixedField_directory {W I : List Bool → ℕ} {Bits : List Bool → List Bool}
    (hW : UnaryFn W) (hBits : Bits ∈ FP) (hI : UnaryFn I) :
    DirectoryNat fun x => fixedFieldValue (W x) (Bits x) (I x) := by
  simpa only [fixedFieldValue, LinearProgramming.binValLE_eq_fromBitsLE] using
    DirectoryNat.read (blockOf_mem_FP hW hBits hI)

/-- The number of earlier shifts is polynomial-time in unary, since it is at most 2d. -/
theorem shiftedCubeWitnessShift_unary {D : List Bool → ℕ} {Bits : List Bool → List Bool}
    (hD : UnaryFn D) (hBits : Bits ∈ FP) :
    UnaryFn fun x => fixedFieldValue (shiftedGridBits (D x)) (Bits x) 0 := by
  have hk := fixedField_directory (shiftedGridBits_unary hD) hBits (UnaryFn.const 0)
  refine (DirectoryNat.minUnary ((UnaryFn.const 2).mul hD) hk).of_eq fun x => ?_
  apply Nat.min_eq_right
  have hlt := fixedFieldValue_lt (shiftedGridBits (D x)) (Bits x) 0
  by_cases hd : 0 < D x
  · exact hlt.le.trans (shiftedGridCount_spec hd).2.1
  · have hz : D x = 0 := Nat.eq_zero_of_not_pos hd
    rw [hz]
    rw [hz] at hlt
    have hOne : (2 : ℕ) ^ shiftedGridBits 0 = 1 := by decide
    rw [hOne] at hlt
    omega

/-- The verifier checks the exact shifted witness length and radial guard in polynomial time. -/
theorem shiftedCubeWitnessValid_fpPred {D P R : List Bool → ℕ} {Bits : List Bool → List Bool}
    (hD : UnaryFn D) (hP : UnaryFn P) (hR : UnaryFn R) (hBits : Bits ∈ FP) :
    FPPred fun x => validShiftedCubeWitness (D x) (P x) (R x) (Bits x) := by
  have hs := shiftedGridBits_unary hD
  have hshift := fixedField_directory hs hBits (UnaryFn.const 0)
  have htail := drop_mem_FP hBits hs
  have hfield := fixedField_directory hP.lift (mem_FP_comp pairFst_mem_FP htail) UnaryFn.index
  have hlt := (hfield.add (DirectoryNat.constant 1)).lt (DirectoryNat.twoPow hP.lift)
  have hver : FPPred fun y => (pairSnd y).length < R (pairFst y) →
      fixedFieldValue (P (pairFst y)) ((Bits (pairFst y)).drop
        (shiftedGridBits (D (pairFst y)))) (pairSnd y).length + 1 < 2 ^ P (pairFst y) :=
    ((FPPred.lt UnaryFn.index hR.lift).not.or hlt).of_iff fun _ => by
      simp only [Function.comp_apply]
      tauto
  refine ((FPPred.eq (UnaryFn.length hBits) (shiftedCubeWitnessLength_unary hD hP)).and
    ((hshift.eq (DirectoryNat.constant 0)).or (FPPred.forall_lt hD hver))).of_iff fun x => ?_
  simp only [validShiftedCubeWitness, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- The center denominator has one bit for halving and one block for the shift. -/
def shiftedCubeCenterExponent (d p : ℕ) : ℕ := p + shiftedGridBits d + 1

/-- The center denominator exponent is polynomial-time in unary. -/
theorem shiftedCubeCenterExponent_unary {D P : List Bool → ℕ} (hD : UnaryFn D)
    (hP : UnaryFn P) : UnaryFn fun x => shiftedCubeCenterExponent (D x) (P x) :=
  (hP.add (shiftedGridBits_unary hD)).add (UnaryFn.const 1)

/-- The signed dyadic evaluator receives this nonnegative numerator for each center coordinate. -/
def shiftedCubeCenterNumerator (d p : ℕ) (bits : List Bool) (i : ℕ) : ℕ :=
  let s := shiftedGridBits d
  let l := fixedFieldValue p (bits.drop s) i
  let k := fixedFieldValue s bits 0
  (2 * l + 1) * shiftedGridCount d + 2 * k

/-- The center is read exactly, with angular coordinates in the same real intervals as the cube. -/
theorem shiftedCubeCenterNumerator_spec (d p : ℕ) (bits : List Bool) (i : Fin d) :
    (shiftedCubeCenterNumerator d p bits i.val : ℝ) / (2 : ℝ) ^ shiftedCubeCenterExponent d p =
      (shiftedCubeFromWitness d p bits).center i := by
  have hshift : (shiftedCubeFromWitness d p bits).shift.val =
      fixedFieldValue (shiftedGridBits d) bits 0 :=
    fixedFields_val (shiftedGridBits d) 1 bits 0
  have hinterval : ((shiftedCubeFromWitness d p bits).intervals i).val =
      fixedFieldValue p (bits.drop (shiftedGridBits d)) i.val :=
    fixedFields_val p d (bits.drop (shiftedGridBits d)) i
  simp only [ShiftedCubeIndex.center, ShiftedCubeIndex.left, shiftedIntervalLeft, hshift, hinterval]
  simp only [targetRadix, shiftedCubeCenterNumerator, shiftedCubeCenterExponent,
    shiftedGridCount, Int.cast_natCast, Nat.cast_add, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, pow_add, pow_one]
  field_simp
  ring

/-- Write the serialized signed numerator list for evaluation at the shifted center. -/
def shiftedCubeCenterPoint (d p : ℕ) (bits : List Bool) : List Bool :=
  DataEncode.bitstringEncode (List.ofFn fun i : Fin d =>
    (shiftedCubeCenterNumerator d p bits i.val : ℤ))

private theorem shiftedCubeCenterNumerator_lt (d p : ℕ) (bits : List Bool) (i : ℕ) :
    shiftedCubeCenterNumerator d p bits i < 2 ^ (p + shiftedGridBits d + 2) := by
  let s := shiftedGridBits d
  let l := fixedFieldValue p (bits.drop s) i
  let k := fixedFieldValue s bits 0
  let m := shiftedGridCount d
  have hm : 0 < m := by unfold m shiftedGridCount; positivity
  have hl : l < 2 ^ p := fixedFieldValue_lt _ _ _
  have hk : k < m := fixedFieldValue_lt _ _ _
  have hpow : 1 ≤ (2 : ℕ) ^ p := Nat.one_le_two_pow
  calc
    (2 * l + 1) * m + 2 * k < (2 * 2 ^ p) * m + 2 * m :=
      Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right (by omega) hm) (by omega)
    _ ≤ (2 * 2 ^ p) * m + (2 * 2 ^ p) * m :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    _ = 2 ^ (p + shiftedGridBits d + 2) := by
      unfold m shiftedGridCount
      rw [pow_add, pow_add, show (2 : ℕ) ^ 2 = 4 by decide]
      ring

private theorem shiftedCubeCenterNumerator_directory {D P I : List Bool → ℕ}
    {Bits : List Bool → List Bool} (hD : UnaryFn D) (hP : UnaryFn P) (hI : UnaryFn I)
    (hBits : Bits ∈ FP) : DirectoryNat fun x => shiftedCubeCenterNumerator
      (D x) (P x) (Bits x) (I x) := by
  have hs := shiftedGridBits_unary hD
  have hshift := fixedField_directory hs hBits (UnaryFn.const 0)
  have htail := drop_mem_FP hBits hs
  have hfield := fixedField_directory hP htail hI
  have hm := DirectoryNat.twoPow hs
  have htwo := DirectoryNat.constant 2
  exact (((htwo.mul hfield).add (DirectoryNat.constant 1)).mul hm).add (htwo.mul hshift)

/-- The nonnegative center numerator fits its signed arithmetic word. -/
theorem shiftedCubeCenterNumerator_fits (d p : ℕ) (bits : List Bool) (i : ℕ) :
    Fits (p + shiftedGridBits d + 3) (shiftedCubeCenterNumerator d p bits i : ℤ) := by
  unfold Fits
  rw [abs_of_nonneg (Int.natCast_nonneg _),
    show p + shiftedGridBits d + 3 - 1 = p + shiftedGridBits d + 2 by rfl]
  exact_mod_cast shiftedCubeCenterNumerator_lt d p bits i

/-- The center numerator at a designated coordinate is a polynomial-time signed word. -/
theorem shiftedCubeCenterNumerator_wordFn {D P I : List Bool → ℕ} {Bits : List Bool → List Bool}
    (hD : UnaryFn D) (hP : UnaryFn P) (hI : UnaryFn I) (hBits : Bits ∈ FP) :
    WordFn (fun x => P x + shiftedGridBits (D x) + 3)
      (fun x => (shiftedCubeCenterNumerator (D x) (P x) (Bits x) (I x) : ℤ)) := by
  have hW := (hP.add (shiftedGridBits_unary hD)).add (UnaryFn.const 3)
  have hbits := shiftedCubeCenterNumerator_directory hD hP hI hBits
  have hlen x : (shiftedCubeCenterNumerator (D x) (P x) (Bits x) (I x)).bits.length ≤
      P x + shiftedGridBits (D x) + 3 := by
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr (shiftedCubeCenterNumerator_lt _ _ _ _)).trans (by omega)
  simpa only [Nat.fromBitsLE_bits] using binaryValue_wordFn hW hbits hlen

/-- All center numerators are computed and serialized without expanding binary values to unary. -/
theorem shiftedCubeCenterPoint_mem_FP {D P : List Bool → ℕ} {Bits : List Bool → List Bool}
    (hD : UnaryFn D) (hP : UnaryFn P) (hBits : Bits ∈ FP) :
    (fun x => shiftedCubeCenterPoint (D x) (P x) (Bits x)) ∈ FP :=
  nonnegativeIntVectorEncode_mem_FP hD
    (shiftedCubeCenterNumerator_wordFn hD.lift hP.lift UnaryFn.index
      (mem_FP_comp pairFst_mem_FP hBits))
    (fun x i => shiftedCubeCenterNumerator_fits (D x) (P x) (Bits x) i)
    (fun _ _ => Int.natCast_nonneg _)

end Sandwich
