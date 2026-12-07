import SchubertSandwich.Paper.ConditionalBox.Angles
import SchubertSandwich.Paper.ConditionalBox.BoxMap

/-! # The sign-box parametrization of the polar source -/

noncomputable section

namespace Sandwich

open CompactIncidence Schubert.FinPermutation

local notation "d[" n "]" => (2 * (n * n))

/-- The closed-cube representative of a sign-box point uses its given radii
and the normalized angle of each chosen semicircle. -/
def targetBoxNormalizedLift {n : ℕ} (negative : Fin d[n] → Bool) (x : Fin d[n] → ℝ) :
    Fin d[n] → ℝ :=
  fun i => if i.val < n * (n - 1) then x i else normalizedAngle (targetBoxAngle (negative i) (x i))

private theorem targetBoxNormalizedLift_mem {n : ℕ} (negative : Fin d[n] → Bool)
    {x : Fin d[n] → ℝ} (hx : x ∈ targetBoxDomain n) :
    targetBoxNormalizedLift negative x ∈ Set.Icc 0 1 := by
  have hb (i : Fin d[n]) : targetBoxNormalizedLift negative x i ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hi : i.val < n * (n - 1)
    · simpa only [targetBoxNormalizedLift, ite_eq_left hi] using
        (show x i ∈ Set.Icc (if i.val < n * (n - 1) then 0 else -1) 1 from hx i)
    · rw [targetBoxNormalizedLift, ite_eq_right hi]
      exact Set.Ico_subset_Icc_self (normalizedAngle_mem _)
  exact ⟨fun i => (hb i).1, fun i => (hb i).2⟩

/-- The product parametrization of the polar source by one sign box. -/
def targetBoxParam {n : ℕ} (negative : Fin d[n] → Bool) (u v w : Equiv.Perm (Fin n))
    (bal : length w = length u + length v) (x : targetBoxDomain n) :
    PolarParameterSpace (schubertWords u v w) :=
  wrapSchubertSource u v w bal (targetBoxNormalizedLift negative x.val)
    (targetBoxNormalizedLift_mem negative x.property)

private theorem targetBoxNormalizedLift_shift {n : ℕ} (negative : Fin d[n] → Bool)
    (x : Fin d[n] → ℝ) :
    ∃ m : Fin d[n] → ℤ, (∀ i : Fin d[n], i.val < n * (n - 1) → m i = 0) ∧
      targetBoxNormalizedLift negative x = targetBoxLift negative x + fun i => (m i : ℝ) := by
  classical
  have h (i : Fin d[n]) :
      ∃ k : ℤ, (i.val < n * (n - 1) → k = 0) ∧
        targetBoxNormalizedLift negative x i = targetBoxLift negative x i + k := by
    by_cases hi : i.val < n * (n - 1)
    · exact ⟨0, fun _ => rfl, by simp [targetBoxNormalizedLift, targetBoxLift, hi]⟩
    · obtain ⟨k, hk⟩ := normalizedAngle_coe_sub (rationalSemicircleAngle (negative i) (x i))
      exact ⟨k, fun h => (hi h).elim,
        by
          simpa only [targetBoxNormalizedLift, targetBoxLift, ite_eq_right hi,
            targetBoxAngle] using hk⟩
  choose m hm he using h
  exact ⟨m, hm, funext he⟩

/-- Evaluating the rational sign-box map is evaluation after polar parametrization. -/
theorem targetBoxMap_eq_evIm {n : ℕ} (negative : Fin d[n] → Bool)
    (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v)
    (x : targetBoxDomain n) :
    targetBoxMap negative u v w bal x.val = evIm u v w (targetBoxParam negative u v w bal x) := by
  obtain ⟨m, hm, he⟩ := targetBoxNormalizedLift_shift negative x.val
  have hr (i : Fin (schubertWords u v w).size) :
      m (finCongr (schubertWords_dimension u v w bal)
        (sourceIndexEquiv (schubertWords u v w) (.inl i))) = 0 :=
    hm _ ((schubertSource_radial_iff u v w bal _).mp ⟨i, rfl⟩)
  have hp := congrArg targetCoords
    (schubertIncidence_add_integer_angles u v w bal (targetBoxLift negative x.val) m hr)
  rw [targetBoxParam, evIm_wrap, he]
  exact hp.symm

/-- Any sign-box lift with the original radii and the original angular
classes represents the same point of the polar source. -/
theorem targetBoxParam_eq_of_shift {n : ℕ} (negative : Fin d[n] → Bool)
    (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v)
    (x : targetBoxDomain n) (ω : PolarParameterSpace (schubertWords u v w))
    (m : Fin d[n] → ℤ) (hr : ∀ i : Fin d[n], i.val < n * (n - 1) → m i = 0)
    (hshift : targetBoxLift negative x.val =
      schubertPolarLift u v w bal ω + fun i => (m i : ℝ)) :
    targetBoxParam negative u v w bal x = ω := by
  let a := targetBoxNormalizedLift negative x.val
  let y := schubertPolarLift u v w bal ω
  have ha : a ∈ Set.Icc 0 1 := targetBoxNormalizedLift_mem negative x.property
  have hy : y ∈ Set.Icc 0 1 := schubertPolarLift_mem_Icc u v w bal ω
  obtain ⟨k, hk, hnorm⟩ := targetBoxNormalizedLift_shift negative x.val
  change a = targetBoxLift negative x.val + (fun i => (k i : ℝ)) at hnorm
  rw [hshift] at hnorm
  have he (i : Fin d[n]) : a i = y i + (m i : ℝ) + (k i : ℝ) :=
    congrFun hnorm i
  change wrapSchubertSource u v w bal a ha = ω
  rw [← wrapSchubertSource_schubertPolarLift u v w bal ω]
  apply (wrapSchubertSource_eq_iff_seams u v w bal a y ha hy).mpr
  constructor
  · intro i hi
    rw [he i, hr i hi, hk i hi, Int.cast_zero, add_zero, add_zero]
  · intro i _
    apply (unitAddCircle_coe_eq_iff_endpoints ⟨ha.1 i, ha.2 i⟩ ⟨hy.1 i, hy.2 i⟩).mp
    have hzero (v : ℤ) : ((v : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨v, by simp [zsmul_eq_mul]⟩
    rw [he i, AddCircle.coe_add, AddCircle.coe_add, hzero, hzero, add_zero, add_zero]

end Sandwich
