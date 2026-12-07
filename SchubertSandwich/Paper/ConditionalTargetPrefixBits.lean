import SchubertSandwich.Paper.ConditionalTargetDyadicEncoding
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Data.Finset.Max

/-! # Reading a cleared dyadic prefix by bit index -/

open scoped BigOperators

namespace Sandwich

/-- The sum of distinct binary powers has a one exactly at the listed exponents. -/
private theorem testBit_sum_powers (S : Finset ℕ) (j : ℕ) :
    (∑ e ∈ S, (2 : ℕ) ^ e).testBit j = decide (j ∈ S) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert e S hlt ih =>
    have hne : e ∉ S := fun he => (lt_irrefl e) (hlt e he)
    have hsmall : ∑ k ∈ S, (2 : ℕ) ^ k < 2 ^ e :=
      Nat.geomSum_lt (by decide) hlt
    have hadd : 2 ^ e + (∑ k ∈ S, (2 : ℕ) ^ k) =
        2 ^ e ||| (∑ k ∈ S, (2 : ℕ) ^ k) := by
      simpa only [Nat.mul_one] using Nat.two_pow_add_eq_or_of_lt hsmall 1
    rw [Finset.sum_insert hne, hadd, Nat.testBit_or, Nat.testBit_two_pow, ih]
    by_cases he : j = e
    · simp [he]
    · simp [Finset.mem_insert, he, Ne.symm he]

private def prefixPower {d L : ℕ} (b : ℕ) (i : Fin d) (r : Fin L) : ℕ :=
  b * (d * L - targetCoordinateNumber i * (r.val + 1))

private theorem prefixPower_injective {d L b : ℕ} (hb : 0 < b) (i : Fin d) :
    Function.Injective (prefixPower b i : Fin L → ℕ) := by
  intro r r' he
  let p := targetCoordinateNumber i
  have hp : 0 < p := Nat.succ_pos _
  have hle (t : Fin L) : p * (t.val + 1) ≤ d * L :=
    Nat.mul_le_mul (Nat.succ_le_of_lt i.isLt) (Nat.succ_le_of_lt t.isLt)
  have he' : d * L - p * (r.val + 1) = d * L - p * (r'.val + 1) :=
    Nat.eq_of_mul_eq_mul_left hb he
  have hprod : p * (r.val + 1) = p * (r'.val + 1) := by
    have h₁ := hle r
    have h₂ := hle r'
    omega
  have hs := Nat.eq_of_mul_eq_mul_left hp hprod
  exact Fin.ext (Nat.succ.inj hs)

/-- Clear every prefix by the same denominator as its full table. -/
def targetPrefixNumerator {d L : ℕ} (b : ℕ) (i : Fin d) (s : ℕ) (a : Fin L → Bool) : ℕ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val + 1 < s ∧ a r = true), 2 ^ prefixPower b i r

/-- The cleared integer numerator represents the specified real prefix. -/
theorem targetPrefixNumerator_value {d L : ℕ} (b : ℕ) (i : Fin d) (s : ℕ) (a : Fin L → Bool) :
    (targetPrefixNumerator b i s a : ℝ) * targetRadix (b * (d * L)) =
      targetPrefix b (targetCoordinateNumber i) s a := by
  let digits (r : Fin L) := decide (r.val + 1 < s) && a r
  calc
    _ = (targetDyadicPair (d := d) b digits).center i := by
      unfold targetPrefixNumerator TargetDyadicPair.center targetDyadicPair
      dsimp only
      congr 1
      simp only [Finset.sum_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : r.val + 1 < s <;> cases ha : a r <;>
        simp [digits, hr, ha, prefixPower]
    _ = targetFromBits b digits i := congrFun (targetDyadicPair_spec (d := d) b digits).1 i
    _ = _ := by
      unfold targetFromBits targetPrefix
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : r.val + 1 < s <;> cases ha : a r <;>
        simp [digits, hr, ha, targetDigit]

private theorem targetPrefixNumerator_bit {d L b : ℕ} (hb : 0 < b) (i : Fin d)
    (s j : ℕ) (a : Fin L → Bool) :
    (targetPrefixNumerator b i s a).testBit j = true ↔
      ∃ r : Fin L, r.val + 1 < s ∧ a r = true ∧ j = prefixPower b i r := by
  let S := Finset.univ.filter (fun r : Fin L => r.val + 1 < s ∧ a r = true)
  have hsum : (∑ k ∈ S.image (prefixPower b i), (2 : ℕ) ^ k) = targetPrefixNumerator b i s a :=
    Finset.sum_image (prefixPower_injective hb i).injOn
  rw [← hsum, testBit_sum_powers]
  simp only [decide_eq_true_eq, Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨r, ⟨hr, ha⟩, he⟩ => ⟨r, hr, ha, he.symm⟩,
    fun ⟨r, hr, ha, he⟩ => ⟨r, ⟨hr, ha⟩, he.symm⟩⟩

/-- Recover the possible table address of a bit by two quotient and remainder tests. -/
def targetPrefixAddress {d L : ℕ} (b : ℕ) (i : Fin d) (s j : ℕ) : Option (Fin L) :=
  let k := d * L - j / b
  let p := targetCoordinateNumber i
  let r := k / p
  if h : j % b = 0 ∧ k % p = 0 ∧ 0 < r ∧ r ≤ L ∧ r < s then
    some ⟨r - 1, by omega⟩
  else none

private theorem targetPrefixAddress_eq {d L b : ℕ} (hb : 0 < b) (i : Fin d)
    (s j : ℕ) (r : Fin L) :
    targetPrefixAddress b i s j = some r ↔ r.val + 1 < s ∧ j = prefixPower b i r := by
  let p := targetCoordinateNumber i
  let k := d * L - j / b
  have hp : 0 < p := Nat.succ_pos _
  change (if h : j % b = 0 ∧ k % p = 0 ∧ 0 < k / p ∧ k / p ≤ L ∧ k / p < s then
      some ⟨k / p - 1, by omega⟩ else none) = some r ↔
    r.val + 1 < s ∧ j = b * (d * L - p * (r.val + 1))
  constructor
  · split
    next h =>
      intro he
      have hr : k / p - 1 = r.val := congrArg Fin.val (Option.some.inj he)
      have hr' : k / p = r.val + 1 := by omega
      have hk : k = p * (r.val + 1) := by
        have hdiv := Nat.div_add_mod k p
        rw [hr', h.2.1, Nat.add_zero] at hdiv
        exact hdiv.symm
      have hkpos : 0 < k := hk.symm ▸ Nat.mul_pos hp (Nat.succ_pos _)
      have hle : j / b ≤ d * L := (Nat.sub_pos_iff_lt.mp hkpos).le
      have hq : j / b = d * L - p * (r.val + 1) := by
        rw [← hk]
        exact (Nat.sub_sub_self hle).symm
      have hj := Nat.div_add_mod j b
      rw [h.1, Nat.add_zero, hq] at hj
      exact ⟨by rw [← hr']; exact h.2.2.2.2, hj.symm⟩
    next _ => simp
  · rintro ⟨hrs, hj⟩
    have hrem : j % b = 0 := by rw [hj, Nat.mul_mod_right]
    have hq : j / b = d * L - p * (r.val + 1) := by
      rw [hj, Nat.mul_div_cancel_left _ hb]
    have hbound : p * (r.val + 1) ≤ d * L :=
      Nat.mul_le_mul (Nat.succ_le_of_lt i.isLt) (Nat.succ_le_of_lt r.isLt)
    have hk : k = p * (r.val + 1) := by dsimp only [k]; rw [hq]; omega
    have hr' : k / p = r.val + 1 := by rw [hk, Nat.mul_div_cancel_left _ hp]
    have h : j % b = 0 ∧ k % p = 0 ∧ 0 < k / p ∧ k / p ≤ L ∧ k / p < s := by
      refine ⟨hrem, ?_, ?_, ?_, ?_⟩
      · rw [hk, Nat.mul_mod_right]
      · rw [hr']; exact Nat.succ_pos _
      · rw [hr']; exact Nat.succ_le_of_lt r.isLt
      · rwa [hr']
    rw [dite_eq_left h]
    apply congrArg some
    apply Fin.ext
    change k / p - 1 = r.val
    rw [hr', Nat.add_sub_cancel]

/-- One bit of the cleared prefix is recovered by reading at most one earlier table entry. -/
theorem targetPrefixNumerator_read {d L b : ℕ} (hb : 0 < b) (i : Fin d)
    (s j : ℕ) (a : Fin L → Bool) :
    (targetPrefixNumerator b i s a).testBit j = (targetPrefixAddress b i s j).elim false a := by
  apply Bool.eq_iff_iff.mpr
  rw [targetPrefixNumerator_bit hb]
  constructor
  · rintro ⟨r, hs, ha, he⟩
    rw [(targetPrefixAddress_eq hb i s j r).2 ⟨hs, he⟩]
    exact ha
  · cases h : targetPrefixAddress b i s j with
    | none => simp
    | some r =>
      intro ha
      obtain ⟨hs, he⟩ := (targetPrefixAddress_eq hb i s j r).1 h
      exact ⟨r, hs, ha, he⟩


private theorem tableExponent_le_radius (d L : ℕ) :
    d * L ≤ targetRadiusExponent d L := by
  unfold targetRadiusExponent
  exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans
    (Nat.mul_le_mul_right _ (by omega))

private def midpointPower {d L : ℕ} (b : ℕ) (i : Fin d) (r : Fin L) : ℕ :=
  b * targetRadiusExponent d L - (b * targetCoordinateNumber i) * (r.val + 1)

private theorem midpointDigit_le_radius {d L : ℕ} (b : ℕ) (i : Fin d) (r : Fin L) :
    (b * targetCoordinateNumber i) * (r.val + 1) ≤ b * targetRadiusExponent d L := by
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul (Nat.succ_le_of_lt i.isLt)
    (Nat.succ_le_of_lt r.isLt)).trans (tableExponent_le_radius d L))

/-- The integer coefficient of a midpoint equation with denominator `1 / τ`. -/
def endpointMidpointNumerator {d L : ℕ} (b : ℕ) (i : Fin d) (start : ℕ) (a : Fin L → Bool) :
    ℕ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val + 1 < start ∧ a r = true),
    2 ^ midpointPower b i r

/-- The coefficient in (6.27a) is the real midpoint divided by the tolerance. -/
theorem endpointMidpointNumerator_value {d L : ℕ} (b : ℕ) (i : Fin d) (start : ℕ)
    (a : Fin L → Bool) :
    (endpointMidpointNumerator b i start a : ℝ) =
      targetPrefix b (targetCoordinateNumber i) start a / encodedTargetRadius b d L := by
  let R := targetRadiusExponent d L
  let shift := b * (R - d * L)
  have hshift (r : Fin L) : midpointPower b i r = prefixPower b i r + shift := by
    unfold midpointPower prefixPower shift
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_assoc]
    have hfirst := Nat.mul_le_mul_left b
      (Nat.mul_le_mul (Nat.succ_le_of_lt i.isLt) (Nat.succ_le_of_lt r.isLt))
    have hlast := Nat.mul_le_mul_left b (tableExponent_le_radius d L)
    change b * (targetCoordinateNumber i * (r.val + 1)) ≤ b * (d * L) at hfirst
    dsimp only [R]
    omega
  have hsum : endpointMidpointNumerator b i start a =
      targetPrefixNumerator b i start a * 2 ^ shift := by
    unfold endpointMidpointNumerator targetPrefixNumerator
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    rw [hshift r, pow_add]
  have hτ : encodedTargetRadius b d L ≠ 0 := by
    unfold encodedTargetRadius
    exact (pow_pos (targetRadix_pos b) _).ne'
  apply (eq_div_iff hτ).mpr
  rw [hsum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← targetPrefixNumerator_value]
  have hexp : b * R = b * (d * L) + shift := by
    dsimp only [shift]
    rw [← Nat.mul_add, Nat.add_sub_of_le (tableExponent_le_radius d L)]
  unfold encodedTargetRadius targetRadix
  rw [inv_pow, ← pow_mul, show b * targetRadiusExponent d L = b * R from rfl, hexp, pow_add]
  field_simp

/-- Subtract the bit position from the denominator exponent, then divide by the coordinate spacing.
A successful test specifies one earlier digit of the oracle prefix. -/
def endpointMidpointQuery {d L : ℕ} (b : ℕ) (i : Fin d) (start position : ℕ) : Option (Fin L) :=
  let delta := b * targetRadiusExponent d L - position
  let spacing := b * targetCoordinateNumber i
  let r := delta / spacing
  if h : delta % spacing = 0 ∧ 0 < r ∧ r ≤ L ∧ r < start then
    some ⟨r - 1, by omega⟩
  else none

/-- The quotient and remainder tests find the corresponding prior table position exactly. -/
theorem endpointMidpointQuery_eq {d L b : ℕ} (hb : 0 < b) (i : Fin d)
    (start position : ℕ) (r : Fin L) :
    endpointMidpointQuery b i start position = some r ↔
      r.val + 1 < start ∧ position = midpointPower b i r := by
  let total := b * targetRadiusExponent d L
  let delta := total - position
  let step := b * targetCoordinateNumber i
  have hp : 0 < step := Nat.mul_pos hb (Nat.succ_pos _)
  change (if h : delta % step = 0 ∧ 0 < delta / step ∧
      delta / step ≤ L ∧ delta / step < start then
        some (⟨delta / step - 1, by omega⟩ : Fin L) else none) = some r ↔
    r.val + 1 < start ∧ position = total - step * (r.val + 1)
  constructor
  · split
    next h =>
      intro code
      have hr : delta / step - 1 = r.val := congrArg Fin.val (Option.some.inj code)
      have hquot : delta / step = r.val + 1 := by omega
      have he := Nat.div_add_mod delta step
      rw [hquot, h.1, Nat.add_zero] at he
      have hpos : 0 < delta := he ▸ Nat.mul_pos hp (Nat.succ_pos _)
      refine ⟨by omega, ?_⟩
      have hindex : position ≤ total := (Nat.sub_pos_iff_lt.mp hpos).le
      rw [he, Nat.sub_sub_self hindex]
    next _ => simp
  · rintro ⟨hstart, hpos⟩
    have hbound : step * (r.val + 1) ≤ total := midpointDigit_le_radius b i r
    have hdelta : delta = step * (r.val + 1) := by
      dsimp only [delta]
      rw [hpos, Nat.sub_sub_self hbound]
    have hquot : delta / step = r.val + 1 := by
      rw [hdelta, Nat.mul_div_cancel_left _ hp]
    have hrem : delta % step = 0 := by rw [hdelta, Nat.mul_mod_right]
    have h : delta % step = 0 ∧ 0 < delta / step ∧ delta / step ≤ L ∧ delta / step < start :=
      ⟨hrem, by rw [hquot]; omega, by rw [hquot]; omega, hquot.symm ▸ hstart⟩
    rw [dite_eq_left h]
    exact congrArg some (Fin.ext (by simp only [hquot, Nat.add_sub_cancel]))

/-- Computing a bit of the midpoint coefficient needs at most one prefix-oracle query. -/
theorem endpointMidpointNumerator_read {d L b : ℕ} (hb : 0 < b) (i : Fin d)
    (start position : ℕ) (a : Fin L → Bool) :
    (endpointMidpointNumerator b i start a).testBit position =
      (endpointMidpointQuery b i start position).elim false a := by
  let S := Finset.univ.filter (fun r : Fin L => r.val + 1 < start ∧ a r = true)
  have hinj : Function.Injective (midpointPower b i : Fin L → ℕ) := by
    intro r t he
    have hr := midpointDigit_le_radius b i r
    have ht := midpointDigit_le_radius b i t
    have he' : (b * targetCoordinateNumber i) * (r.val + 1) =
        (b * targetCoordinateNumber i) * (t.val + 1) := by
      unfold midpointPower at he
      omega
    exact Fin.ext (Nat.succ.inj (Nat.eq_of_mul_eq_mul_left
      (Nat.mul_pos hb (Nat.succ_pos _)) he'))
  have hsum : (∑ e ∈ S.image (midpointPower b i), (2 : ℕ) ^ e) =
      endpointMidpointNumerator b i start a := Finset.sum_image hinj.injOn
  apply Bool.eq_iff_iff.mpr
  rw [← hsum, testBit_sum_powers]
  simp only [decide_eq_true_eq, Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, ⟨hr, ha⟩, he⟩
    rw [(endpointMidpointQuery_eq hb i start position r).mpr ⟨hr, he.symm⟩]
    exact ha
  · cases h : endpointMidpointQuery b i start position with
    | none => simp
    | some r =>
      intro ha
      obtain ⟨hr, he⟩ := (endpointMidpointQuery_eq hb i start position r).mp h
      exact ⟨r, ⟨hr, ha⟩, he.symm⟩

/-- The cleared midpoint is the carry-free sum (6.27a), with a single query per requested bit. -/
theorem endpointMidpoint_spec {d L b : ℕ} (hb : 0 < b) (i : Fin d)
    (start : ℕ) (a : Fin L → Bool) :
    (targetPrefix b (targetCoordinateNumber i) start a / encodedTargetRadius b d L =
      ∑ r : Fin L, if r.val + 1 < start ∧ a r = true then
        (2 : ℝ) ^ (b * targetRadiusExponent d L - b * targetCoordinateNumber i * (r.val + 1))
      else 0) ∧
    ∀ position, (endpointMidpointNumerator b i start a).testBit position =
      (endpointMidpointQuery b i start position).elim false a := by
  refine ⟨?_, fun pos => endpointMidpointNumerator_read hb i start pos a⟩
  rw [← endpointMidpointNumerator_value, endpointMidpointNumerator, Finset.sum_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : r.val + 1 < start ∧ a r = true <;> simp [h, midpointPower]

end Sandwich
