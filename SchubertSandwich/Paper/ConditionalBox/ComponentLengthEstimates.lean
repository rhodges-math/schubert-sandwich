import SchubertSandwich.Paper.ConditionalBox.IntervalUnionBounds

/-! # The two component length inequalities -/

namespace Sandwich

open Set

/-- Both inequalities in (6.21) follow by summing the lifted interval bounds
on each component of the union. -/
theorem targetSlab_component_length {d m p q : ℕ}
    {box : TargetSlab d} (hbox : box.Valid) {τ : ℝ} (hτ : 0 ≤ τ)
    {a b : Fin m → ℝ} {J : Set ℝ} (hJ : J = ⋃ i, Icc (a i) (b i))
    (hm : m ≤ 2 ^ q) (hab : ∀ i, a i ≤ b i)
    (hWidth : ∀ i, b i - a i ≤ (2 : ℝ) ^ p / box.lower box.pivot *
      (((d : ℝ) * Real.sqrt d + 1) * τ +
        ∑ j ∈ Finset.univ.erase box.pivot, box.upper j * box.halfWidth j))
    {y : ℝ} (hy : y ∈ J) :
    let F := (d : ℝ) * Real.sqrt d + 1
    let W := ∑ i ∈ Finset.univ.erase box.pivot, box.upper i * box.halfWidth i
    ∃ l r : ℝ, l ≤ r ∧ connectedComponentIn J y = Icc l r ∧
      r - l ≤ (2 : ℝ) ^ q * ((2 : ℝ) ^ p / box.lower box.pivot * (F * τ + W)) ∧
      (2 : ℝ) ^ q * ((2 : ℝ) ^ p / box.lower box.pivot * (F * τ + W)) ≤
        ((2 : ℝ) ^ (p + q) * F / box.lower box.pivot) * (τ + W) := by
  intro F W
  have hF : 1 ≤ F :=
    le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ =>
    mul_nonneg ((hbox.1 i).2.1.trans (hbox.1 i).2.2.1) (hbox.1 i).1
  have hP : 0 ≤ (2 : ℝ) ^ p / box.lower box.pivot := by
    exact div_nonneg (by positivity) hbox.2.le
  have hB : 0 ≤ (2 : ℝ) ^ p / box.lower box.pivot * (F * τ + W) :=
    mul_nonneg hP (add_nonneg (mul_nonneg (zero_le_one.trans hF) hτ) hW)
  obtain ⟨l, r, hlr, hEq, hlen⟩ := intervalUnion_component_bound hJ hm hab hB hWidth hy
  refine ⟨l, r, hlr, hEq, ?_, ?_⟩
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using hlen
  have hsum : F * τ + W ≤ F * (τ + W) := by
    rw [mul_add]
    exact add_le_add le_rfl (le_mul_of_one_le_left hW hF)
  calc
    _ ≤ (2 : ℝ) ^ q * ((2 : ℝ) ^ p / box.lower box.pivot * (F * (τ + W))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hP) (by positivity)
    _ = _ := by rw [pow_add]; ring

end Sandwich
