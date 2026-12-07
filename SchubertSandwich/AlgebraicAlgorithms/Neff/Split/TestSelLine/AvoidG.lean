import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelLine.Corr
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.GcdScheduleCorrect

/-! # Tests selection, line gadgets: the gcd plane of the segment test

On a loaded pair `remainderPairBits U V`, `avoidGcdSchedule q size` outputs the prefix bits of
`avoidPoly U V size`: `V` if `U = 0`, `U` if `V = 0`, else `integerGcdPair U V size`.
Its rational normalization is that of `gcd U V` in every case. -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-! ## The polynomial -/

/-- The integer gcd representative, with the zero cases handled directly. -/
noncomputable def avoidPoly (U V : ℤ[X]) (size : ℕ) : ℤ[X] :=
  if U = 0 then V else if V = 0 then U else integerGcdPair U V size

/-- The normalized rational image of the avoidance polynomial is the normalized rational gcd. -/
theorem avoidPoly_normalize (U V : ℤ[X]) {size : ℕ} (hs : U.natDegree + V.natDegree ≤ size) :
    normalize ((avoidPoly U V size).map (Int.castRingHom ℚ)) =
      normalize (EuclideanDomain.gcd (U.map (Int.castRingHom ℚ)) (V.map (Int.castRingHom ℚ))) := by
  unfold avoidPoly
  by_cases hU : U = 0
  · subst hU
    simp [EuclideanDomain.gcd_zero_left]
  · rw [ite_eq_right hU]
    by_cases hV : V = 0
    · subst hV
      simp [EuclideanDomain.gcd_zero_right]
    · rw [ite_eq_right hV]
      exact integerGcdPair_normalize U V hs

/-- Each coefficient of the integer gcd representative fits the Cramer numerator budget. -/
theorem avoidPoly_coeff_bound {U V : ℤ[X]} {size bits : ℕ} (hs : U.natDegree + V.natDegree ≤ size)
    (hU : ∀ j, |U.coeff j| ≤ (2 : ℤ) ^ bits) (hV : ∀ j, |V.coeff j| ≤ (2 : ℤ) ^ bits) (j : ℕ) :
    |(avoidPoly U V size).coeff j| ≤ (2 : ℤ) ^ remainderNumeratorBits size bits := by
  have hle : (2 : ℤ) ^ bits ≤ 2 ^ remainderNumeratorBits size bits :=
    pow_le_pow_right₀ (by norm_num) (by unfold remainderNumeratorBits; omega)
  unfold avoidPoly
  by_cases hU0 : U = 0
  · rw [ite_eq_left hU0]; exact (hV j).trans hle
  · rw [ite_eq_right hU0]
    by_cases hV0 : V = 0
    · rw [ite_eq_left hV0]; exact (hU j).trans hle
    · rw [ite_eq_right hV0]; exact integerGcdPair_coeff_bound hs hU hV j

/-- The gcd representative has degree at most the common input degree bound. -/
theorem avoidPoly_natDegree_le {U V : ℤ[X]} {size degree : ℕ} (hs : U.natDegree + V.natDegree
    ≤ size)
    (hUd : U.natDegree ≤ degree) (hVd : V.natDegree ≤ degree) :
    (avoidPoly U V size).natDegree ≤ degree := by
  unfold avoidPoly
  by_cases hU0 : U = 0
  · rw [ite_eq_left hU0]; exact hVd
  · rw [ite_eq_right hU0]
    by_cases hV0 : V = 0
    · rw [ite_eq_left hV0]; exact hUd
    · rw [ite_eq_right hV0]
      have hn := integerGcdPair_normalize U V hs
      have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
      have hU' : U.map (Int.castRingHom ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hU0
      have h : ((integerGcdPair U V size).map (Int.castRingHom ℚ)).natDegree ≤
          (U.map (Int.castRingHom ℚ)).natDegree := by
        rw [← natDegree_normalize, hn, natDegree_normalize]
        exact natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left _ _) hU'
      rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj] at h
      omega

/-! ## Zero flags of the two planes -/

/-- `U ≠ 0` at `0`, `V ≠ 0` at `2 ^ q`. -/
abbrev avoidZero (q : ℕ) : LayerSchedule :=
  (corrFlags q).routeInto ((balancedDisjunction q).replicate 2)
    (selBlockRoute (2 ^ q) (2 ^ q) (fun b i => .copy ((b * 2 ^ q + i) * 2 ^ q)))

/-- The zero-test bank detects a nonzero coefficient in each input plane. -/
theorem avoidZero_contents {q : ℕ} {U V : ℤ[X]} (hU : ∀ j, signedWordFits (2 ^ q) (U.coeff j))
    (hV : ∀ j, signedWordFits (2 ^ q) (V.coeff j)) (b : Fin 2) :
    (avoidZero q).contents (remainderPairBits (q := q) U V) (avoidZero q).depth (b.val * 2 ^ q) =
      decide (∃ i : Fin (2 ^ q), (if b.val = 0 then U else V).coeff i ≠ 0) := by
  rw [LayerSchedule.routeInto_contents]
  have h := replicate_selBlockRoute (balancedDisjunction q)
    (fun b i => AddressedGate.copy ((b * 2 ^ q + i) * 2 ^ q))
    ((corrFlags q).contents (remainderPairBits (q := q) U V) (corrFlags q).depth) b ⟨0,
      Nat.two_pow_pos q⟩
  rw [Nat.add_zero] at h
  refine h.trans ?_
  rw [← (balancedDisjunction q).eval_eq_contents _ ⟨0, Nat.one_pos⟩]
  refine (balancedDisjunction_eval _).trans (decide_eq_decide.mpr (exists_congr fun i => ?_))
  rw [AddressedGate.eval]
  rcases b with ⟨_ | _ | b, hb⟩
  · rw [show ((⟨0, hb⟩ : Fin 2).val * 2 ^ q + i.val) * 2 ^ q = i.val * 2 ^ q by simp,
      corrFlags_U hU i.isLt, ite_eq_left (rfl : (⟨0, hb⟩ : Fin 2).val = 0)]
    simp
  · rw [show ((⟨1, hb⟩ : Fin 2).val * 2 ^ q + i.val) * 2 ^ q = (i.val + 2 ^ q) * 2 ^ q by
    simp; ring,
      corrFlags_V hV i.isLt, ite_eq_right (by simp : ¬ (⟨1, hb⟩ : Fin 2).val = 0)]
    simp
  · omega

/-- When the degree fits the plane, a nonzero coefficient exists exactly when the polynomial is
nonzero. -/
theorem exists_coeff_ne_zero_iff {X : ℤ[X]} {n : ℕ} (h : X.natDegree < n) :
    (∃ i : Fin n, X.coeff i ≠ 0) ↔ X ≠ 0 := by
  constructor
  · rintro ⟨i, hi⟩ rfl
    simp at hi
  · intro hX
    exact ⟨⟨X.natDegree, h⟩, leadingCoeff_ne_zero.mpr hX⟩

/-! ## The multiplexer -/

/-- The gcd plane, the zero flags, the pair. -/
abbrev avoidMuxBank (q size : ℕ) : LayerSchedule :=
  (integerGcdSchedule q size).parallelPair ((avoidZero q).parallelPair (pairSource q))

/-- Gcd bits, pair bits, `nzU ∧ nzV`, `¬ nzV`, `¬ nzU`. -/
def muxGate1 (q RG RZ w : ℕ) : AddressedGate :=
  if w < 2 ^ q * 2 ^ q then .copy w
  else if w < 3 * (2 ^ q * 2 ^ q) then .copy (RG + (RZ + (w - 2 ^ q * 2 ^ q)))
  else if w = 3 * (2 ^ q * 2 ^ q) then .conj (RG + 0 * 2 ^ q) (RG + 1 * 2 ^ q)
  else if w = 3 * (2 ^ q * 2 ^ q) + 1 then .neg (RG + 1 * 2 ^ q)
  else .neg (RG + 0 * 2 ^ q)

/-- The three guarded planes. -/
def muxGate2 (q w : ℕ) : AddressedGate :=
  if w < 2 ^ q * 2 ^ q then .conj (3 * (2 ^ q * 2 ^ q)) w
  else if w < 2 * (2 ^ q * 2 ^ q) then .conj (3 * (2 ^ q * 2 ^ q) + 1) w
  else .conj (3 * (2 ^ q * 2 ^ q) + 2) w

/-- Merge two gated coefficient planes and carry the third to the final multiplexer layer. -/
def muxGate3 (q w : ℕ) : AddressedGate :=
  if w < 2 ^ q * 2 ^ q then .disj w (2 ^ q * 2 ^ q + w) else .copy (2 ^ q * 2 ^ q + w)

/-- The last multiplexer gate takes the disjunction of two addressed plane bits. -/
def muxGate4 (q w : ℕ) : AddressedGate := .disj w (2 ^ q * 2 ^ q + w)

/-- Select the gcd plane, or the nonzero original operand when the other operand vanishes. -/
abbrev muxTail (S : LayerSchedule) (q RG RZ : ℕ) : LayerSchedule :=
  gateLayer (gateLayer (gateLayer (gateLayer S (3 * (2 ^ q * 2 ^ q) + 3) (muxGate1 q RG RZ))
    (3 * (2 ^ q * 2 ^ q)) (muxGate2 q)) (2 * (2 ^ q * 2 ^ q)) (muxGate3 q)) (2 ^ q * 2 ^ q)
      (muxGate4 q)

/-- The gcd plane of the segment test. -/
abbrev avoidGcdSchedule (q size : ℕ) : LayerSchedule :=
  muxTail (avoidMuxBank q size) q (integerGcdSchedule q size).resultCount (avoidZero q).resultCount

section MuxTail

variable (S : LayerSchedule) (q RG RZ : ℕ) (input : Fin S.literalCount → Bool)

private abbrev M1 := gateLayer S (3 * (2 ^ q * 2 ^ q) + 3) (muxGate1 q RG RZ)
private abbrev M2 := gateLayer (M1 S q RG RZ) (3 * (2 ^ q * 2 ^ q)) (muxGate2 q)
private abbrev M3 := gateLayer (M2 S q RG RZ) (2 * (2 ^ q * 2 ^ q)) (muxGate3 q)

private theorem m1_g {w : ℕ} (hw : w < 2 ^ q * 2 ^ q) :
    (M1 S q RG RZ).contents input (M1 S q RG RZ).depth w = S.contents input S.depth w := by
  rw [gateLayer_contents (i := w) _ _ _ _ (by omega), muxGate1, ite_eq_left hw, AddressedGate.eval]

private theorem m1_p {w : ℕ} (hw : w < 2 * (2 ^ q * 2 ^ q)) :
    (M1 S q RG RZ).contents input (M1 S q RG RZ).depth (2 ^ q * 2 ^ q + w) =
      S.contents input S.depth (RG + (RZ + w)) := by
  rw [gateLayer_contents (i := 2 ^ q * 2 ^ q + w) _ _ _ _ (by omega), muxGate1,
    ite_eq_right (by omega), ite_eq_left (by omega), AddressedGate.eval, Nat.add_sub_cancel_left]

private theorem m1_a :
    (M1 S q RG RZ).contents input (M1 S q RG RZ).depth (3 * (2 ^ q * 2 ^ q)) =
      (S.contents input S.depth (RG + 0 * 2 ^ q) && S.contents input S.depth (RG + 1 * 2 ^ q)) := by
  rw [gateLayer_contents (i := 3 * (2 ^ q * 2 ^ q)) _ _ _ _ (by omega), muxGate1,
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, AddressedGate.eval]

private theorem m1_nv :
    (M1 S q RG RZ).contents input (M1 S q RG RZ).depth (3 * (2 ^ q * 2 ^ q) + 1) =
      !S.contents input S.depth (RG + 1 * 2 ^ q) := by
  rw [gateLayer_contents (i := 3 * (2 ^ q * 2 ^ q) + 1) _ _ _ _ (by omega), muxGate1,
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
    AddressedGate.eval]

private theorem m1_nu :
    (M1 S q RG RZ).contents input (M1 S q RG RZ).depth (3 * (2 ^ q * 2 ^ q) + 2) =
      !S.contents input S.depth (RG + 0 * 2 ^ q) := by
  rw [gateLayer_contents (i := 3 * (2 ^ q * 2 ^ q) + 2) _ _ _ _ (by omega), muxGate1,
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right
      (by omega),
    AddressedGate.eval]

private theorem m2_0 {w : ℕ} (hw : w < 2 ^ q * 2 ^ q) :
    (M2 S q RG RZ).contents input (M2 S q RG RZ).depth w =
      ((S.contents input S.depth (RG + 0 * 2 ^ q) && S.contents input S.depth (RG + 1 * 2 ^ q)) &&
        S.contents input S.depth w) := by
  rw [gateLayer_contents (i := w) _ _ _ _ (by omega), muxGate2, ite_eq_left hw, AddressedGate.eval,
    m1_a, m1_g S q RG RZ input hw]

private theorem m2_1 {w : ℕ} (hw : w < 2 ^ q * 2 ^ q) :
    (M2 S q RG RZ).contents input (M2 S q RG RZ).depth (2 ^ q * 2 ^ q + w) =
      ((!S.contents input S.depth (RG + 1 * 2 ^ q)) && S.contents input S.depth (RG +
        (RZ + w))) := by
  rw [gateLayer_contents (i := 2 ^ q * 2 ^ q + w) _ _ _ _ (by omega), muxGate2,
    ite_eq_right (by omega), ite_eq_left (by omega), AddressedGate.eval, m1_nv,
    m1_p S q RG RZ input (by omega)]

private theorem m2_2 {w : ℕ} (hw : w < 2 ^ q * 2 ^ q) :
    (M2 S q RG RZ).contents input (M2 S q RG RZ).depth (2 ^ q * 2 ^ q + (2 ^ q * 2 ^ q + w)) =
      ((!S.contents input S.depth (RG + 0 * 2 ^ q)) &&
        S.contents input S.depth (RG + (RZ + (2 ^ q * 2 ^ q + w)))) := by
  rw [gateLayer_contents (i := 2 ^ q * 2 ^ q + (2 ^ q * 2 ^ q + w)) _ _ _ _ (by omega), muxGate2,
    ite_eq_right (by omega), ite_eq_right (by omega), AddressedGate.eval, m1_nu,
    m1_p S q RG RZ input (by omega)]

/-- The terminal coefficient bit is the disjunction of the three cases selected by operand flags. -/
theorem muxTail_contents {w : ℕ} (hw : w < 2 ^ q * 2 ^ q) :
    (muxTail S q RG RZ).contents input (muxTail S q RG RZ).depth w =
      ((((S.contents input S.depth (RG + 0 * 2 ^ q) && S.contents input S.depth (RG + 1 * 2 ^ q)) &&
          S.contents input S.depth w) ||
        ((!S.contents input S.depth (RG + 1 * 2 ^ q)) && S.contents input S.depth (RG +
          (RZ + w)))) ||
        ((!S.contents input S.depth (RG + 0 * 2 ^ q)) &&
          S.contents input S.depth (RG + (RZ + (2 ^ q * 2 ^ q + w))))) := by
  rw [gateLayer_contents (i := w) _ _ _ _ hw, muxGate4, AddressedGate.eval,
    gateLayer_contents (i := w) _ _ _ _ (by omega),
    gateLayer_contents (i := 2 ^ q * 2 ^ q + w) _ _ _ _ (by omega), muxGate3, muxGate3,
    ite_eq_left hw, ite_eq_right (by omega), AddressedGate.eval, AddressedGate.eval,
    m2_0 S q RG RZ input hw, m2_1 S q RG RZ input hw, m2_2 S q RG RZ input hw]

end MuxTail

/-! ## The gcd plane on a loaded pair -/

/-- The gcd circuit returns the coefficient bits of the integer gcd representative. -/
theorem avoidGcdSchedule_eval {q size bits : ℕ} (hq : 0 < q) (hsize : size + 1 ≤ 2 ^ q)
    (hfit : remainderDeterminantBits size bits + 1 < 2 ^ q) (hw : bits + 1 < 2 ^ q)
    {U V : ℤ[X]} (hs : U.natDegree + V.natDegree ≤ size)
    (hU : ∀ j, |U.coeff j| ≤ (2 : ℤ) ^ bits) (hV : ∀ j, |V.coeff j| ≤ (2 : ℤ) ^ bits)
    (k b : Fin (2 ^ q)) :
    (avoidGcdSchedule q size).contents (remainderPairBits (q := q) U V) (avoidGcdSchedule q
      size).depth
        (k.val * 2 ^ q + b.val) =
      modularBit (((avoidPoly U V size).coeff k.val : ℤ) : Word q) b := by
  have hUf : ∀ j, signedWordFits (2 ^ q) (U.coeff j) := fun j =>
    signedWordFits_of_abs_le (bound := bits) hw (hU j)
  have hVf : ∀ j, signedWordFits (2 ^ q) (V.coeff j) := fun j =>
    signedWordFits_of_abs_le (bound := bits) hw (hV j)
  have hUd : U.natDegree < 2 ^ q := by omega
  have hVd : V.natDegree < 2 ^ q := by omega
  have hkb : k.val * 2 ^ q + b.val < 2 ^ q * 2 ^ q := block_address_lt k b
  refine (muxTail_contents (avoidMuxBank q size) q _ _ (remainderPairBits (q := q) U V)
    hkb).trans ?_
  -- the bank reads
  have hRG : (integerGcdSchedule q size).resultCount = 2 ^ q * 2 ^ q := rfl
  have hRZ : (avoidZero q).resultCount = 2 * 2 ^ q := rfl
  have hz : ∀ t : Fin 2, (avoidMuxBank q size).contents (remainderPairBits (q := q) U V)
      (avoidMuxBank q size).depth ((integerGcdSchedule q size).resultCount + t.val * 2 ^ q) =
        decide (∃ i : Fin (2 ^ q), (if t.val = 0 then U else V).coeff i ≠ 0) := by
    intro t
    have ht : t.val * 2 ^ q < 2 * 2 ^ q := by
      have := fin2_mul_add_lt (q := q) t (Nat.two_pow_pos q); omega
    rw [LayerSchedule.parallelPair_right_contents (integerGcdSchedule q size)
        ((avoidZero q).parallelPair (pairSource q)) rfl _ (Nat.lt_add_right _ ht),
      LayerSchedule.parallelPair_left_contents (avoidZero q) (pairSource q) rfl _ ht]
    exact avoidZero_contents hUf hVf t
  have hp : ∀ {w : ℕ} (hw : w < 2 * (2 ^ q * 2 ^ q)), (avoidMuxBank q size).contents
      (remainderPairBits (q := q) U V) (avoidMuxBank q size).depth
      ((integerGcdSchedule q size).resultCount + ((avoidZero q).resultCount + w)) =
        remainderPairBits (q := q) U V ⟨w, hw⟩ := by
    intro w hw
    rw [LayerSchedule.parallelPair_right_contents (integerGcdSchedule q size)
        ((avoidZero q).parallelPair (pairSource q)) rfl _ (Nat.add_lt_add_left hw _),
      LayerSchedule.parallelPair_right_contents (avoidZero q) (pairSource q) rfl _ hw]
    exact bitSource_contents _ ⟨w, hw⟩
  have h0 : (avoidMuxBank q size).contents (remainderPairBits (q := q) U V) (avoidMuxBank q
    size).depth
      ((integerGcdSchedule q size).resultCount + 0 * 2 ^ q) =
        decide (∃ i : Fin (2 ^ q), U.coeff i ≠ 0) := hz 0
  have h1 : (avoidMuxBank q size).contents (remainderPairBits (q := q) U V) (avoidMuxBank q
    size).depth
      ((integerGcdSchedule q size).resultCount + 1 * 2 ^ q) =
        decide (∃ i : Fin (2 ^ q), V.coeff i ≠ 0) := hz 1
  rw [h0, h1, hp (w := k.val * 2 ^ q + b.val) (by omega),
    hp (w := 2 ^ q * 2 ^ q + (k.val * 2 ^ q + b.val)) (by omega)]
  have hpU : remainderPairBits (q := q) U V ⟨k.val * 2 ^ q + b.val, by omega⟩ =
      modularBit ((U.coeff k.val : ℤ) : Word q) b := pairBits_fst U V k.isLt b.isLt _
  have hpV : remainderPairBits (q := q) U V ⟨2 ^ q * 2 ^ q + (k.val * 2 ^ q + b.val), by omega⟩ =
      modularBit ((V.coeff k.val : ℤ) : Word q) b := pairBits_snd U V k.isLt b.isLt _
  have hzU : decide (∃ i : Fin (2 ^ q), U.coeff i ≠ 0) = decide (U ≠ 0) :=
    decide_eq_decide.mpr (exists_coeff_ne_zero_iff hUd)
  have hzV : decide (∃ i : Fin (2 ^ q), V.coeff i ≠ 0) = decide (V ≠ 0) :=
    decide_eq_decide.mpr (exists_coeff_ne_zero_iff hVd)
  rw [hpU, hpV, hzU, hzV]
  have hG : U ≠ 0 → V ≠ 0 → (avoidMuxBank q size).contents (remainderPairBits (q := q) U V)
      (avoidMuxBank q size).depth (k.val * 2 ^ q + b.val) =
        modularBit (((integerGcdPair U V size).coeff k.val : ℤ) : Word q) b := by
    intro hU0 hV0
    have hg : (integerGcdSchedule q size).circuit.eval (remainderPairBits (q := q) U V)
        (polynomialPrefixAddress k b) = modularBit (((integerGcdPair U V size).coeff k.val
          : ℤ) : Word q) b :=
      integerGcdSchedule_eval hq hsize hfit hw hU0 hV0 hs hU hV k b
    rw [LayerSchedule.parallelPair_left_contents (integerGcdSchedule q size)
      ((avoidZero q).parallelPair (pairSource q)) rfl _ (by rw [hRG]; exact hkb)]
    exact ((integerGcdSchedule q size).eval_eq_contents _ (polynomialPrefixAddress k
      b)).symm.trans hg
  unfold avoidPoly
  by_cases hU0 : U = 0
  · subst hU0
    simp [modularBit]
  · by_cases hV0 : V = 0
    · subst hV0
      simp [hU0, modularBit]
    · rw [hG hU0 hV0]
      simp [hU0, hV0]

end RelativizedClasses
