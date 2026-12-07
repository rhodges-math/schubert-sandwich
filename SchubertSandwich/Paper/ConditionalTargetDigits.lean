import SchubertSandwich.CompactIncidence.TargetBox
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Round

/-! # Encoding a truth table in a dyadic target

Each coordinate encodes the same digits at its own spacing. The index of
a coordinate or table digit in a Lean finite type is one less than its
index in the formulas.
-/

noncomputable section

namespace Sandwich

open CompactIncidence
open scoped BigOperators

/-- The one-based index of a coordinate. -/
def targetCoordinateNumber {d : ℕ} (i : Fin d) : ℕ :=
  i.val + 1

/-- The real inverse power of two that determines the digit spacing. -/
def targetRadix (b : ℕ) : ℝ :=
  ((2 : ℝ) ^ b)⁻¹

/-- The exponent of the exclusion radius for a table with L entries. -/
def targetRadiusExponent (d L : ℕ) : ℕ :=
  4 * d * (L + 2)

/-- The radius of the closed neighborhood of the exceptional values. -/
def encodedTargetRadius (b d L : ℕ) : ℝ :=
  targetRadix b ^ targetRadiusExponent d L

/-- The contribution of a bit at a specified digit position. -/
def targetDigit (b i r : ℕ) (a : Bool) : ℝ :=
  if a then targetRadix b ^ (i * r) else 0

/-- The dyadic prefix in one coordinate, before the one-based position s. -/
def targetPrefix {L : ℕ} (b i s : ℕ) (a : Fin L → Bool) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val + 1 < s),
    targetDigit b i (r.val + 1) (a r)

/-- The point with the table encoded at all coordinate spacings. -/
def targetFromBits {d L : ℕ} (b : ℕ) (a : Fin L → Bool) : Fin d → ℝ :=
  fun i => ∑ r : Fin L, targetDigit b (targetCoordinateNumber i) (r.val + 1) (a r)

/-- The radix, encoded coordinates and exceptional-neighborhood radius. -/
theorem targetFromBits_spec {d L : ℕ} (b : ℕ) (a : Fin L → Bool) :
    targetRadix b = ((2 : ℝ) ^ b)⁻¹ ∧
      (∀ i : Fin d, targetFromBits b a i =
        ∑ r : Fin L, (if a r then (1 : ℝ) else 0) *
          targetRadix b ^ ((i.val + 1) * (r.val + 1))) ∧
      targetRadiusExponent d L = 4 * d * (L + 2) ∧
      encodedTargetRadius b d L = targetRadix b ^ targetRadiusExponent d L := by
  refine ⟨rfl, fun i => ?_, rfl, rfl⟩
  unfold targetFromBits
  apply Finset.sum_congr rfl
  intro r _
  cases a r <;> simp [targetDigit, targetCoordinateNumber]

/-- Each coordinate is the sum of the bits in the positions specified in (6.23). -/
theorem targetFromBits_binary {d L : ℕ} (b : ℕ) (a : Fin L → Bool) (i : Fin d) :
    targetFromBits b a i = ∑ r : Fin L, (if a r then (1 : ℝ) else 0) *
      ((2 : ℝ) ^ (b * (i.val + 1) * (r.val + 1)))⁻¹ := by
  rw [(targetFromBits_spec b a).2.1 i]
  apply Finset.sum_congr rfl
  intro r _
  rw [targetRadix, inv_pow, ← pow_mul, ← Nat.mul_assoc]

/-- The tolerance is the inverse power of two used in Section 6.3. -/
theorem encodedTargetRadius_binary (b d L : ℕ) :
    encodedTargetRadius b d L = ((2 : ℝ) ^ (4 * b * d * (L + 2)))⁻¹ := by
  unfold encodedTargetRadius targetRadix targetRadiusExponent
  rw [inv_pow, ← pow_mul, show b * (4 * d * (L + 2)) = 4 * b * d * (L + 2) by ring]

/-- The exceptional tolerance is smaller than the least place value in (6.23). -/
theorem encodedTargetRadius_spec (b d L : ℕ) :
    encodedTargetRadius b d L = ((2 : ℝ) ^ (4 * b * d * (L + 2)))⁻¹ ∧
    (0 < b → 0 < d → encodedTargetRadius b d L < ((2 : ℝ) ^ (b * d * L))⁻¹) := by
  refine ⟨encodedTargetRadius_binary b d L, fun hb hd => ?_⟩
  rw [encodedTargetRadius_binary]
  have hbase : 1 < (2 : ℝ) := by norm_num
  rw [← one_div, ← one_div]
  apply one_div_lt_one_div_of_lt (by positivity)
  apply pow_lt_pow_right₀ hbase
  calc
    b * d * L < (b * d) * (L + 2) := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos hb hd)
    _ ≤ 4 * b * d * (L + 2) := Nat.mul_le_mul_right (L + 2)
      (Nat.mul_le_mul_right d (Nat.le_mul_of_pos_left b (by decide)))

/-- The radix is always positive. -/
theorem targetRadix_pos (b : ℕ) : 0 < targetRadix b := by
  unfold targetRadix
  positivity

/-- Increasing the exponent decreases the radix. -/
theorem targetRadix_antitone : Antitone targetRadix := by
  intro b₁ b₂ h
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h)

/-- The nonzero digits give a target in the box, with its full closed counting cube. -/
def EncodedTargetInBox : Prop :=
  ∀ {n L b : ℕ}, 2 ≤ n → 2 ≤ L → Nat.clog 2 (100 * n) + 4 ≤ b →
    ∀ a : Fin L → Bool,
      let t : Fin (2 * (n * n)) → ℝ := targetFromBits b a
      let τ := encodedTargetRadius b (2 * (n * n)) L
      (∀ i, 0 ≤ t i ∧ t i < 2 * targetRadix b) ∧
        t ∈ targetBox n ∧ Metric.closedBall t (τ / 4) ⊆ targetBox n

private theorem digit_sum_lt {b L d : ℕ} (hb : 2 ≤ b) (a : Fin L → Bool) (i : Fin d) :
    0 ≤ targetFromBits b a i ∧ targetFromBits b a i < 2 * targetRadix b := by
  let ρ := targetRadix b
  have hρ : 0 < ρ := targetRadix_pos b
  have hquarter : ρ ≤ 1 / 4 := (targetRadix_antitone hb).trans_eq (by norm_num [targetRadix])
  have h₁ : ρ < 1 := by linarith
  unfold targetFromBits
  refine ⟨Finset.sum_nonneg fun r _ => ?_, ?_⟩
  · unfold targetDigit
    split <;> positivity
  calc
    ∑ r : Fin L, targetDigit b (targetCoordinateNumber i) (r.val + 1) (a r)
        ≤ ∑ r : Fin L, ρ ^ (r.val + 1) := by
      apply Finset.sum_le_sum
      intro r _
      unfold targetDigit
      split
      · have he : r.val + 1 ≤ targetCoordinateNumber i * (r.val + 1) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        rw [← Nat.add_sub_of_le he, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hρ.le _) (pow_le_one₀ hρ.le h₁.le)
      · positivity
    _ = (∑ r ∈ Finset.range L, ρ ^ r) * ρ := by
      simp only [pow_succ, ← Finset.sum_mul]
      rw [Fin.sum_univ_eq_sum_range (fun r => ρ ^ r)]
    _ ≤ (1 - ρ)⁻¹ * ρ := by
      apply mul_le_mul_of_nonneg_right _ hρ.le
      simpa [div_eq_mul_inv] using geom_sum_Ico_le_of_lt_one (m := 0) (n := L) hρ.le h₁
    _ < 2 * ρ := by
      apply mul_lt_mul_of_pos_right _ hρ
      rw [inv_eq_one_div, div_lt_iff₀ (by linarith : 0 < 1 - ρ)]
      linarith

/-- The encoded point and its full counting cube lie inside the open target box. -/
theorem encodedTargetInBox_spec : EncodedTargetInBox := by
  intro n L b hn _ hb a
  dsimp only
  have hbpos : 2 ≤ b := by omega
  have hsmall : targetRadix b ≤ beta n / 16 := by
    apply (targetRadix_antitone hb).trans_eq
    norm_num [targetRadix, beta, pow_add, div_eq_mul_inv, mul_comm]
  have hbase := beta_pos n
  have hradix := targetRadix_pos b
  have hlt : targetRadix b ≤ 1 := by
    have h := targetRadix_antitone (Nat.zero_le b)
    simpa [targetRadix] using h
  have hτ : encodedTargetRadius b (2 * (n * n)) L ≤ targetRadix b := by
    have hK : 0 < targetRadiusExponent (2 * (n * n)) L := by
      unfold targetRadiusExponent
      positivity
    unfold encodedTargetRadius
    rw [← Nat.sub_add_cancel hK, pow_succ]
    exact mul_le_of_le_one_left hradix.le (pow_le_one₀ hradix.le hlt)
  have hdigit := digit_sum_lt hbpos (d := 2 * (n * n)) a
  refine ⟨hdigit, mem_targetBox.mpr (fun i => ⟨by linarith [(hdigit i).1],
    by linarith [(hdigit i).2]⟩), ?_⟩
  intro y hy
  have hnorm : ‖y - targetFromBits b a‖ ≤ encodedTargetRadius b (2 * (n * n)) L / 4 := by
    simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hy
  apply mem_targetBox.mpr
  intro i
  have hi : |y i - targetFromBits b a i| ≤ encodedTargetRadius b (2 * (n * n)) L / 4 := by
    have hnonneg : 0 ≤ encodedTargetRadius b (2 * (n * n)) L / 4 :=
      div_nonneg (pow_nonneg hradix.le _) (by norm_num)
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      (pi_norm_le_iff_of_nonneg hnonneg).mp hnorm i
  obtain ⟨hlow, hhigh⟩ := abs_le.mp hi
  exact ⟨by linarith [(hdigit i).1], by linarith [(hdigit i).2]⟩

/-- A bounded bin records the magnitude of each signed normal coordinate. -/
def TargetNormalBins {d : ℕ} (b K : ℕ) (normal : Fin d → ℝ)
    (m : Fin d → Fin (K + 1)) : Prop :=
  (∀ i, |normal i| ≤ targetRadix b ^ (m i).val ∧
    ((m i).val < K → targetRadix b ^ ((m i).val + 1) ≤ |normal i|)) ∧
    ∃ i, (m i).val = 0

/-- Every coordinate-maximal unit normal admits bins with at least one zero bin. -/
def TargetNormalBinsExist : Prop :=
  ∀ {d b K : ℕ}, 0 < b → ∀ normal : Fin d → ℝ, (∀ i, |normal i| ≤ 1) →
    (∃ i, |normal i| = 1) → ∃ m, TargetNormalBins b K normal m

private theorem bounded_bin {ρ a : ℝ} (ha : a ≤ 1) (K : ℕ) :
    ∃ m ≤ K, a ≤ ρ ^ m ∧ (m < K → ρ ^ (m + 1) ≤ a) := by
  induction K with
  | zero => exact ⟨0, le_rfl, by simpa using ha, fun h => (Nat.not_lt_zero _ h).elim⟩
  | succ K ih =>
    obtain ⟨m, hm, hu, hl⟩ := ih
    by_cases h : m < K
    · exact ⟨m, by omega, hu, fun _ => hl h⟩
    have hmk : m = K := by omega
    subst m
    by_cases hnext : ρ ^ (K + 1) ≤ a
    · exact ⟨K, by omega, hu, fun _ => hnext⟩
    exact ⟨K + 1, le_rfl, le_of_lt (lt_of_not_ge hnext), fun h => (lt_irrefl _ h).elim⟩

/-- Bin selection works simultaneously at every coordinate of the signed normal. -/
theorem targetNormalBinsExist_spec : TargetNormalBinsExist := by
  intro d b K hb normal hbound hmax
  let ρ := targetRadix b
  have hρ : 0 < ρ := targetRadix_pos b
  have hhalf : ρ ≤ 1 / 2 := (targetRadix_antitone hb).trans_eq (by norm_num [targetRadix])
  have hlt : ρ < 1 := by linarith
  choose m hm hup hlo using fun i => bounded_bin (ρ := ρ) (hbound i) K
  refine ⟨fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩, fun i => ⟨hup i, hlo i⟩, ?_⟩
  obtain ⟨i, hi⟩ := hmax
  refine ⟨i, ?_⟩
  by_contra hm0
  exact (not_lt_of_ge (hi ▸ hup i)) (pow_lt_one₀ hρ.le hlt hm0)

end Sandwich
