import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelPass.StageC
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.WordZero

/-! # Tests selection, pass block: variation bound, point values and widths -/

namespace PolynomialSystems

open Polynomial

section Variation

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A missing sign at the start does not affect the number of sign variations. -/
theorem passSignVariation_none_cons (l : List (Option Bool)) :
    signVariation (none :: l) = signVariation l := rfl

/-- A missing sign after the first entry can be skipped when counting variations. -/
theorem passSignVariation_cons_none (a : Option Bool) (l : List (Option Bool)) :
    signVariation (a :: none :: l) = signVariation (a :: l) := by
  cases a <;> rfl

private theorem passSignVariation_some_le :
    ∀ (l : List (Option Bool)) (a : Bool), signVariation (some a :: l) ≤ l.length
  | [], _ => by simp
  | none :: l, a => by
    rw [passSignVariation_cons_none]
    exact (passSignVariation_some_le l a).trans (by simp)
  | some b :: l, a => by
    rw [signVariation_cons_pair]
    have := passSignVariation_some_le l b
    simp only [List.length_cons]
    split <;> omega

/-- The number of sign variations is bounded by the length of the sign list. -/
theorem passSignVariation_le_length : ∀ l : List (Option Bool), signVariation l ≤ l.length
  | [] => le_of_eq rfl
  | none :: l => by
    rw [passSignVariation_none_cons]
    exact (passSignVariation_le_length l).trans (by simp)
  | some a :: l => (passSignVariation_some_le l a).trans (by simp)

omit [IsStrictOrderedRing K] in
/-- The Sturm sequence length is bounded by the second polynomial's degree plus two. -/
theorem passSturmSeq_length_le (p q : K[X]) : (sturmSeq p q).length ≤ q.natDegree + 2 := by
  induction p, q using sturmSeq.induct
  next q => simp
  next p q hp ih =>
    rw [sturmSeq_cons hp, List.length_cons]
    by_cases hq : q = 0
    · subst hq
      simp
    by_cases hr : -p % q = 0
    · rw [hr, sturmSeq_zero_right, ite_eq_right hq]
      simp
    · have hlt : (-p % q).natDegree < q.natDegree :=
        natDegree_lt_natDegree hr (EuclideanDomain.mod_lt (-p) hq)
      omega

end Variation

end PolynomialSystems

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial
open scoped Polynomial

/-- Taking a real or imaginary coefficient component cannot increase the degree. -/
theorem passComponent_natDegree_le (p : GaussianRational[X]) (imag : Bool) :
    (rationalComponentPolynomial p imag).natDegree ≤ p.natDegree := by
  unfold rationalComponentPolynomial
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_monomial_le _).trans ?_
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)

/-- Restricting a Gaussian polynomial to an affine line cannot increase the degree. -/
theorem passLine_natDegree_le (q : GaussianRational[X]) (a b : GaussianRational) :
    (rationalLinePolynomial q a b).natDegree ≤ q.natDegree := by
  unfold rationalLinePolynomial
  refine natDegree_comp_le.trans ?_
  have h : (C a + C (b - a) * X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  calc q.natDegree * (C a + C (b - a) * X).natDegree ≤ q.natDegree * 1 :=
        Nat.mul_le_mul_left _ h
    _ = q.natDegree := mul_one _

/-- Contour variations are at most `deg q + 2`. -/
theorem passContourVariation_le (q : GaussianRational[X]) (a b : GaussianRational) (t : ℚ) :
    rationalContourVariation q a b t ≤ q.natDegree + 2 := by
  unfold rationalContourVariation
  dsimp only
  rw [determinantSturmSignListInitial_eq]
  refine (passSignVariation_le_length _).trans ?_
  rw [orderedSturmSignList, List.length_map]
  refine (passSturmSeq_length_le _ _).trans ?_
  have hw := passLine_natDegree_le q a b
  set w := rationalLinePolynomial q a b
  have hv := passComponent_natDegree_le w true
  set u := rationalComponentPolynomial w false
  set v := rationalComponentPolynomial w true
  have hs : (if u.degree < v.degree then determinantPolynomialRemainder v u else v).natDegree ≤
      v.natDegree := by
    split_ifs with h
    · rw [determinantPolynomialRemainder_eq]
      by_cases hu : u = 0
      · rw [hu, EuclideanDomain.mod_zero]
      · have h1 : (v % u).degree < u.degree := EuclideanDomain.mod_lt v hu
        exact natDegree_le_natDegree (h1.le.trans h.le)
    · exact le_rfl
  omega

/-! ## Points -/

/-- Increasing a Gaussian fraction's bit budget preserves its width bounds. -/
theorem passFits_mono {x : GaussianFraction} {u v : ℕ} (h : x.Fits u) (huv : u ≤ v) : x.Fits v :=
  ⟨h.1.trans (Nat.pow_le_pow_right (by norm_num) huv),
    h.2.trans (Nat.pow_le_pow_right (by norm_num) huv)⟩

/-- The Gaussian rational with zero imaginary part is the canonical embedding of its real part. -/
theorem passGR_eq (x : ℚ) : (⟨x, 0⟩ : GaussianRational) = algebraMap ℚ GaussianRational x := by
  apply QuadraticAlgebra.ext <;> simp

namespace PassData

variable (D : PassData)

/-- The center. -/
noncomputable def x : ℚ := (D.m : ℚ) / 2 ^ D.c

/-- The option. -/
noncomputable def split : RationalNeffSplit := ⟨D.x, D.band⟩

/-- The contour radius. -/
noncomputable def R : ℚ :=
  rationalGeometricRadius (64 * D.d ^ 2) (D.c + 3) (passSamples D.d D.r D.c)

/-- The three slopes: low, high, mid. -/
noncomputable def sv (k : ℕ) : ℚ :=
  if k = 0 then D.split.low D.d else if k = 1 then D.split.high D.d else D.split.slope D.d

/-- The center record represents the real dyadic center. -/
theorem center_value : (centerFraction D.c D.m).value = ⟨D.x, 0⟩ := by
  apply QuadraticAlgebra.ext <;> simp [GaussianFraction.value, centerFraction, x]

/-- The shifted record represents the center numerator plus the shift over the same denominator. -/
theorem shift_value (σ : ℤ) : (D.shift σ).value = ⟨((D.m + σ : ℤ) : ℚ) / 2 ^ D.c, 0⟩ := by
  apply QuadraticAlgebra.ext <;> simp [GaussianFraction.value, shift]

/-- The negative unit shift subtracts one clearance radius from the center. -/
theorem shift_neg_value : (D.shift (-1)).value = ⟨D.x - (1 / 2 : ℚ) ^ D.c, 0⟩ := by
  rw [shift_value]
  congr 1
  unfold x
  rw [div_pow, one_pow]
  push_cast
  ring

/-- The positive unit shift adds one clearance radius to the center. -/
theorem shift_pos_value : (D.shift 1).value = ⟨D.x + (1 / 2 : ℚ) ^ D.c, 0⟩ := by
  rw [shift_value]
  congr 1
  unfold x
  rw [div_pow, one_pow]
  push_cast
  ring

/-- At positive degree the circuit slope denominator is Neff's band denominator. -/
theorem passD_eq {d : ℕ} (hd : 1 ≤ d) : passD d = neffBandDenominator d := by
  unfold passD neffBandDenominator
  have : 1 ≤ d * (2 * d + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

/-- At positive degree the geometric sampling denominator is sixty-four times the degree squared. -/
theorem passDen_eq {d : ℕ} (hd : 1 ≤ d) : passDen d = 64 * d ^ 2 := by
  unfold passDen
  have : 1 ≤ 64 * d ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

/-- The circuit fraction for each of the three slopes has the prescribed rational value. -/
theorem slope_value (hd : 1 ≤ D.d) {k : ℕ} (hk : k < 3) :
    (D.slope k).value = algebraMap ℚ GaussianRational (D.sv k) := by
  rw [← passGR_eq]
  have hD : (passD D.d : ℚ) = (neffBandDenominator D.d : ℚ) := by rw [passD_eq hd]
  have hpos : (0 : ℚ) < neffBandDenominator D.d := by
    unfold neffBandDenominator; push_cast; positivity
  apply QuadraticAlgebra.ext
  · simp only [GaussianFraction.value, slope, sv, split, RationalNeffSplit.low,
      RationalNeffSplit.high, RationalNeffSplit.slope]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · simp [hD]
    · simp [hD]
    · simp only [ite_eq_right (show ¬ (2 : ℕ) = 0 by norm_num),
        ite_eq_right (show ¬ (2 : ℕ) = 1 by norm_num)]
      push_cast
      rw [hD]
      field_simp
      ring
  · simp [GaussianFraction.value, slope]

/-- At positive degree the circuit radius has the prescribed geometric value. -/
theorem radius_value (hd : 1 ≤ D.d) : D.radius.value = algebraMap ℚ GaussianRational D.R := by
  unfold radius R
  rw [fractionGeometricRadius_value, passDen_eq hd]

/-- Each valid vertex record represents the rational triangle vertex in its given orientation. -/
theorem vertex_value (hd : 1 ≤ D.d) {o k : ℕ} (hk : k < 3) :
    (D.vertex o k).value = rationalSplitVertex (decide (2 ≤ o)) (decide (o % 2 = 1)) D.x D.R
      (D.sv k) := by
  unfold vertex
  exact fractionSplitVertex_value _ _ _ _ _ D.x D.R (D.sv k)
    (by rw [center_value, passGR_eq]) (D.radius_value hd) (D.slope_value hd hk)

/-! ## Widths -/

/-- The bounded center numerator gives a center fraction within the width budget. -/
theorem center_fits (hm : |D.m| ≤ 2 ^ (D.r + D.c + 4)) :
    (centerFraction D.c D.m).Fits (D.r + D.c + 5) := by
  have h1 : (D.m.natAbs : ℤ) ≤ 2 ^ (D.r + D.c + 4) := by rw [Int.natCast_natAbs]; exact hm
  have h2 : D.m.natAbs ≤ 2 ^ (D.r + D.c + 4) := by exact_mod_cast h1
  have h3 : 2 ^ (D.r + D.c + 4) ≤ 2 ^ (D.r + D.c + 5) := Nat.pow_le_pow_right (by norm_num)
    (by omega)
  refine ⟨?_, ?_⟩
  · show D.m.natAbs + (0 : ℤ).natAbs ≤ _
    simp only [Int.natAbs_zero, add_zero]
    omega
  · exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- A shift by at most one keeps the fraction within the center width budget. -/
theorem shift_fits (hm : |D.m| ≤ 2 ^ (D.r + D.c + 4)) {σ : ℤ} (hσ : |σ| ≤ 1) :
    (D.shift σ).Fits (D.r + D.c + 5) := by
  have h1 : |D.m + σ| ≤ 2 ^ (D.r + D.c + 4) + 1 := (abs_add_le _ _).trans (by linarith)
  have h4 : (1 : ℤ) ≤ 2 ^ (D.r + D.c + 4) := one_le_pow₀ (by norm_num)
  have h5 : |D.m + σ| ≤ 2 ^ (D.r + D.c + 5) := by
    rw [pow_succ]
    linarith
  have h2 : ((D.m + σ).natAbs : ℤ) ≤ 2 ^ (D.r + D.c + 5) := by rw [Int.natCast_natAbs]; exact h5
  have h3 : (D.m + σ).natAbs ≤ 2 ^ (D.r + D.c + 5) := by exact_mod_cast h2
  refine ⟨?_, ?_⟩
  · show (D.m + σ).natAbs + (0 : ℤ).natAbs ≤ _
    simp only [Int.natAbs_zero, add_zero]
    exact h3
  · exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The linear and quadratic terms in a slope record fit below the stated power of two. -/
theorem small_le_pow (d : ℕ) : 4 * d ^ 2 + 2 * d + 2 ≤ 2 ^ (4 * d + 4) := by
  have h1 : d < 2 ^ d := Nat.lt_two_pow_self
  have h4 : d * d ≤ 2 ^ d * 2 ^ d := Nat.mul_le_mul h1.le h1.le
  have h5 : d ≤ 2 ^ d * 2 ^ d := h1.le.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos d))
  have h6 : 1 ≤ 2 ^ d * 2 ^ d := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : 2 ^ (4 * d + 4) = 2 ^ d * 2 ^ d * (2 ^ (2 * d) * 16) := by
    rw [show 4 * d + 4 = d + d + 2 * d + 4 by ring, pow_add, pow_add, pow_add]
    ring
  have h3 : 1 ≤ 2 ^ (2 * d) := Nat.one_le_two_pow
  have h7 : 2 ^ d * 2 ^ d * 16 ≤ 2 ^ d * 2 ^ d * (2 ^ (2 * d) * 16) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [h2, sq]
  omega

/-- With an in-range band, each slope fraction fits the degree-dependent width. -/
theorem slope_fits (hb : D.band < 2 * D.d + 1) (k : ℕ) : (D.slope k).Fits (4 * D.d + 4) := by
  have hs := small_le_pow D.d
  have hd : 2 * passD D.d ≤ 4 * D.d ^ 2 + 2 * D.d + 2 := by
    unfold passD
    have e : D.d * (2 * D.d + 1) = 2 * D.d ^ 2 + D.d := by ring
    rw [e]
    omega
  refine ⟨?_, ?_⟩
  · show (if k = 0 then (D.band : ℤ) else if k = 1 then (D.band : ℤ) + 1
      else 2 * (D.band : ℤ) + 1).natAbs + (0 : ℤ).natAbs ≤ _
    simp only [Int.natAbs_zero, add_zero]
    have hle : (if k = 0 then (D.band : ℤ) else if k = 1 then (D.band : ℤ) + 1
        else 2 * (D.band : ℤ) + 1).natAbs ≤ 4 * D.d + 1 := by
      split_ifs <;> omega
    have h4 : 4 * D.d + 1 ≤ 2 ^ (4 * D.d + 4) := by
      have := Nat.lt_two_pow_self (n := 4 * D.d + 4)
      omega
    omega
  · show (if k = 2 then 2 * passD D.d else passD D.d) ≤ _
    split_ifs <;> omega

/-- The geometric radius fraction fits the budget from its precision and sample count. -/
theorem radius_fits :
    D.radius.Fits ((D.c + 3) + (passDen D.d + 1) * passSamples D.d D.r D.c) :=
  fractionGeometricRadius_fits _ _ _ _

/-- The products defining a contour vertex fit the endpoint width bound. -/
theorem vertex_fits (hm : |D.m| ≤ 2 ^ (D.r + D.c + 4)) (hb : D.band < 2 * D.d + 1) (o k : ℕ) :
    (D.vertex o k).Fits (passEndBits D.d D.r D.c) :=
  fractionSplitVertex_fits _ _ (D.center_fits hm) D.radius_fits (D.slope_fits hb k)

/-- Every point used in a line test fits the endpoint width bound. -/
theorem point_fits (hm : |D.m| ≤ 2 ^ (D.r + D.c + 4)) (hb : D.band < 2 * D.d + 1) (p : ℕ) :
    (D.point p).Fits (passEndBits D.d D.r D.c) := by
  have hle : D.r + D.c + 5 ≤ passEndBits D.d D.r D.c := by unfold passEndBits; omega
  unfold point
  split_ifs
  · exact passFits_mono (D.center_fits hm) hle
  · exact passFits_mono (D.shift_fits hm (by norm_num)) hle
  · exact passFits_mono (D.shift_fits hm (by norm_num)) hle
  · exact D.vertex_fits hm hb _ _

end PassData

end RelativizedClasses
