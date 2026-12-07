import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.TestSelCandArm1

/-! # Candidate bank, arm math (part B, second half)

The grid index as a clamped floor, the clearance move through evaluation numerators, and the root
groups through the integer translated components. -/

namespace RelativizedClasses

open Polynomial PolynomialSystems
open scoped Polynomial

private theorem armGrid_top (r c : ℕ) :
    ⌊(2 : ℚ) ^ c * ((2 : ℚ) ^ r / 2)⌋ = ((min 1 (r + c) * 2 ^ (r + c - 1) : ℕ) : ℤ) ∧
      ⌊(2 : ℚ) ^ c * (-(2 : ℚ) ^ r / 2)⌋ = -(2 : ℤ) ^ (r + c - 1) := by
  rcases Nat.eq_zero_or_pos (r + c) with h | h
  · obtain ⟨rfl, rfl⟩ : r = 0 ∧ c = 0 := by omega
    constructor <;> (rw [Int.floor_eq_iff]; norm_num)
  · have e : (2 : ℚ) ^ c * ((2 : ℚ) ^ r / 2) = (((2 : ℤ) ^ (r + c - 1) : ℤ) : ℚ) := by
      have h2 : (2 : ℚ) ^ (r + c) = 2 ^ (r + c - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel h]
      push_cast
      rw [mul_div_assoc', ← pow_add, add_comm c r, h2, mul_div_cancel_right₀ _ two_ne_zero]
    constructor
    · rw [e, Int.floor_intCast, show min 1 (r + c) = 1 by omega, one_mul]
      push_cast
      rfl
    · rw [neg_div, mul_neg, e, ← Int.cast_neg, Int.floor_intCast]

/-- The grid index is the floor of the scaled half displacement clamped to the permitted
interval. -/
theorem gridIndex_clamp (r c : ℕ) (t : ℚ) :
    gridIndex r c t =
      min (((min 1 (r + c) * 2 ^ (r + c - 1) : ℕ) : ℤ))
        (max (-(2 : ℤ) ^ (r + c - 1)) ⌊(2 : ℚ) ^ c * (t / 2)⌋) := by
  have hdiv : ∀ x : ℚ, x / (2 * (1 / 2 : ℚ) ^ c) = 2 ^ c * (x / 2) := by
    intro x
    rw [one_div, inv_pow]
    field_simp
  have hmono : Monotone (fun x : ℚ => ⌊(2 : ℚ) ^ c * (x / 2)⌋) := fun a b hab =>
    Int.floor_mono (by gcongr)
  unfold gridIndex
  rw [hdiv]
  have hm1 : ⌊(2 : ℚ) ^ c * (min ((2 : ℚ) ^ r) (max (-(2 : ℚ) ^ r) t) / 2)⌋ =
      min ⌊(2 : ℚ) ^ c * ((2 : ℚ) ^ r / 2)⌋ ⌊(2 : ℚ) ^ c * (max (-(2 : ℚ) ^ r) t / 2)⌋ :=
    hmono.map_min
  have hm2 : ⌊(2 : ℚ) ^ c * (max (-(2 : ℚ) ^ r) t / 2)⌋ =
      max ⌊(2 : ℚ) ^ c * (-(2 : ℚ) ^ r / 2)⌋ ⌊(2 : ℚ) ^ c * (t / 2)⌋ :=
    hmono.map_max
  rw [hm1, hm2, (armGrid_top r c).1, (armGrid_top r c).2]

/-- The candidate move uses the integer evaluation signs to choose the same nearby grid point. -/
theorem moveNumer_signs {rec : GaussianScaledPolynomial} {P : ℚ[X]} {d : ℕ}
    (hP : rec.value = P.map (algebraMap ℚ GaussianRational)) (hdeg : rec.numerator.natDegree ≤ d)
    (c : ℕ) (m : ℤ) :
    moveNumer P c m =
      if evalNumer rec d c m = 0 then m - 2
      else if evalNumer rec d c m * evalNumer rec d c (m + 1) ≤ 0 then m - 1
      else if evalNumer rec d c m * evalNumer rec d c (m - 1) ≤ 0 then m + 1
      else m := by
  have hK : (0 : ℚ) < ((rec.denominator * (2 ^ c) ^ d : ℕ) : ℚ) := by
    have := rec.denominator_pos
    positivity
  have h0 := evalNumer_eq hP hdeg c m
  have h1 := evalNumer_eq hP hdeg c (m + 1)
  have h2 := evalNumer_eq hP hdeg c (m - 1)
  rw [Int.cast_add, Int.cast_one] at h1
  rw [Int.cast_sub, Int.cast_one] at h2
  generalize ((rec.denominator * (2 ^ c) ^ d : ℕ) : ℚ) = K at hK h0 h1 h2
  have e0 : evalNumer rec d c m = 0 ↔ P.eval ((m : ℚ) / 2 ^ c) = 0 := by
    constructor
    · intro h
      have : P.eval ((m : ℚ) / 2 ^ c) * K = 0 := by rw [← h0, h, Int.cast_zero]
      exact (mul_eq_zero.1 this).resolve_right hK.ne'
    · intro h
      exact_mod_cast (show ((evalNumer rec d c m : ℤ) : ℚ) = 0 by rw [h0, h, zero_mul])
  have key : ∀ (x y : ℤ) (u v : ℚ), (x : ℚ) = u * K → (y : ℚ) = v * K → (x * y ≤ 0 ↔ u * v
    ≤ 0) := by
    intro x y u v hx hy
    have hxy : ((x * y : ℤ) : ℚ) = (u * v) * (K * K) := by push_cast; rw [hx, hy]; ring
    have hKK : 0 < K * K := mul_pos hK hK
    constructor
    · intro h
      have h' : ((x * y : ℤ) : ℚ) ≤ 0 := by exact_mod_cast h
      rw [hxy] at h'
      by_contra hc
      have hc' : 0 < u * v := lt_of_not_ge hc
      nlinarith
    · intro h
      have h' : (u * v) * (K * K) ≤ 0 := by nlinarith
      rw [← hxy] at h'
      exact_mod_cast h'
  unfold moveNumer
  simp only [e0, key _ _ _ _ h0 h1, key _ _ _ _ h0 h2]

/-- `groupRoot_eq`, given the scaling invariance of `quotientRootAt`. -/
theorem armGroupRoot_eq_of
    (hCmul : ∀ {U V : ℚ[X]} {l : ℚ}, l ≠ 0 → U ≠ 0 → V ≠ 0 → V.natDegree < U.natDegree → ∀ j : ℕ,
      quotientRootAt (C l * U) (C l * V) j = quotientRootAt U V j)
    {rec : GaussianScaledPolynomial} {P : ℚ[X]} {d : ℕ} (hd : 1 ≤ d)
    (hPd : P.natDegree = d) (hP : rec.value = P.map (algebraMap ℚ GaussianRational))
    (hdeg : rec.numerator.natDegree ≤ d) (c e t : ℕ) :
    groupRoot P c e t =
      quotientRootAt ((shiftComp rec d (e - (c + d)) ((c + d) - e) false).map (Int.castRingHom ℚ))
        ((shiftComp rec d (e - (c + d)) ((c + d) - e) true).map (Int.castRingHom ℚ))
          (d - 1 - t) := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at hPd; omega
  have hpos : ((rec.denominator * (2 ^ ((c + d) - e)) ^ d : ℕ) : ℚ) ≠ 0 := by
    have := rec.denominator_pos
    positivity
  have hE : slotExponent c d e = (((e - (c + d) : ℕ) : ℤ) - ((c + d - e : ℕ) : ℤ)) := by
    unfold slotExponent
    omega
  have hd1 : 1 ≤ P.natDegree := hPd ▸ hd
  unfold groupRoot
  rw [shiftComp_map hP hdeg, shiftComp_map hP hdeg, ite_eq_right Bool.false_ne_true,
    ite_eq_left rfl,
    hCmul hpos (shiftU_ne_zero _ hP0) (shiftV_ne_zero _ hd1)
      (by rw [shiftU_natDegree _ hP0, shiftV_natDegree _ hd1]; omega), hPd, hE]

end RelativizedClasses
