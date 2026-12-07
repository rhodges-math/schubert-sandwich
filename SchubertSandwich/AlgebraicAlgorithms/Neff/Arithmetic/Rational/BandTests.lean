
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Rational.BoundaryCheck
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Rational.Quadrature
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.BandCountTest

/-! # Exact rational tests for the splitting rays and cone counts -/

namespace PolynomialSystems

open Complex Polynomial Finset
open scoped Polynomial BigOperators Classical

/-- Test the four finite rays by the determinant boundary-root check. -/
noncomputable def rationalSplitRaysClear (q : GaussianRational[X]) (x R slope : ℚ) : Bool :=
  ([false, true] : List Bool).all fun right =>
    ([false, true] : List Bool).all fun upper =>
      rationalLineAvoidsRoots q ⟨x, 0⟩ (rationalSplitVertex right upper x R slope)

private theorem rationalSplitRaysClear_eq {q : GaussianRational[X]} {x R slope : ℚ} :
    rationalSplitRaysClear q x R slope = true ↔ ∀ right upper,
      rationalLineAvoidsRoots q ⟨x, 0⟩ (rationalSplitVertex right upper x R slope) = true := by
  have h (b : Bool) : b ∈ ([false, true] : List Bool) := by cases b <;> simp
  simp only [rationalSplitRaysClear, List.all_eq_true]
  exact ⟨fun f r u => f r (h r) u (h u), fun f r _ u _ => f r u⟩

private theorem splitCenter_cast (x : ℚ) :
    GaussianRational.toComplex (⟨x, 0⟩ : GaussianRational) = (↑(x : ℝ) : ℂ) := by
  apply Complex.ext <;> simp

private theorem splitRay_ne (right upper : Bool) {x R slope : ℚ} (hR : 0 < (R : ℝ)) :
    GaussianRational.toComplex (⟨x, 0⟩ : GaussianRational) ≠
      GaussianRational.toComplex (rationalSplitVertex right upper x R slope) := by
  intro he
  rw [splitCenter_cast, rationalSplitVertex_cast] at he
  have h := congrArg Complex.re he
  cases right <;> simp [neffSplitDirection, Complex.mul_re] at h <;>
    rw [h, Rat.cast_zero] at hR <;> exact (lt_irrefl _ hR)

private theorem eval_eq_zero_iff_listedRoot {ι : Type*} [Fintype ι] {p : ℂ[X]}
    (roots : ι → ℂ) (lead : ℂ) (hlead : lead ≠ 0)
    (hfac : p = C lead * ∏ i, (X - C (roots i))) (z : ℂ) :
    p.eval z = 0 ↔ ∃ i, z = roots i := by
  rw [hfac]
  simp [eval_prod, hlead, Finset.prod_eq_zero_iff, sub_eq_zero]

/-- Checking the four finite segments is equivalent to checking the complete
ray equations when the root radius lies inside their horizontal extent. -/
theorem rationalSplitRaysClear_spec {ι : Type*} [Fintype ι] {q : GaussianRational[X]}
    (roots : ι → ℂ) (lead : ℂ) (hlead : lead ≠ 0)
    (hfac : q.map GaussianRational.toComplex = C lead * ∏ i, (X - C (roots i)))
    (hq : (q.map GaussianRational.toComplex).Separable)
    {x R slope : ℚ} {cap : ℝ} (hx : |(x : ℝ)| ≤ cap) (hR : 2 * cap < (R : ℝ))
    (hγ : 0 ≤ (slope : ℝ)) (hbound : ∀ i, |(roots i).re| ≤ cap) :
    rationalSplitRaysClear q x R slope = true ↔
      ∀ i, |(roots i).im| ≠ (slope : ℝ) * |(roots i).re - (x : ℝ)| := by
  have hR' : 0 < (R : ℝ) := by linarith [abs_nonneg (x : ℝ)]
  rw [rationalSplitRaysClear_eq]
  have htest (right upper : Bool) :=
    rationalLineAvoidsRoots_eq_true_iff q ⟨x, 0⟩ (rationalSplitVertex right upper x R slope)
      hq (splitRay_ne right upper hR')
  constructor
  · intro h i he
    have hdist : |(roots i).re - (x : ℝ)| ≤ (R : ℝ) := by
      have h := abs_sub_le ((roots i).re) 0 (x : ℝ)
      simp only [sub_zero, zero_sub, abs_neg] at h
      linarith [hbound i]
    obtain ⟨right, upper, t, ht, heq⟩ := exists_splitRay_parameter_of_equality hR' hdist he
    have hn := (htest right upper).mp (h right upper) t ht
    rw [splitCenter_cast, rationalSplitVertex_cast, heq] at hn
    exact hn ((eval_eq_zero_iff_listedRoot roots lead hlead hfac _).mpr ⟨i, rfl⟩)
  · intro h right upper
    apply (htest right upper).mpr
    intro t ht he
    rw [splitCenter_cast, rationalSplitVertex_cast] at he
    obtain ⟨i, hi⟩ := (eval_eq_zero_iff_listedRoot roots lead hlead hfac _).mp he
    have hline := contourPoint_neffRay_abs_relation right upper (x : ℝ) hR'.le hγ ht.1
    exact h i (hi ▸ hline)

/-- A positive slope uses the triangle count. A clear zero slope has zero count. -/
noncomputable def rationalSplitConeCount (q : GaussianRational[X]) (right : Bool) (x R slope
    : ℚ) : ℕ :=
  if slope = 0 then 0 else
    (rationalTriangleTwiceCount q ⟨x, 0⟩ (rationalSplitVertex right (!right) x R slope)
      (rationalSplitVertex right right x R slope)).toNat / 2

/-- On clear rays, the rational counter counts exactly the roots in the cone. -/
theorem rationalSplitConeCount_eq {ι : Type*} [Fintype ι] {q : GaussianRational[X]}
    (roots : ι → ℂ) (lead : ℂ) (hlead : lead ≠ 0)
    (hfac : q.map GaussianRational.toComplex = C lead * ∏ i, (X - C (roots i)))
    (right : Bool) {x R slope : ℚ} {cap : ℝ} (hx : |(x : ℝ)| ≤ cap) (hR : 2 * cap < (R : ℝ))
    (hγ : 0 ≤ (slope : ℝ)) (hbound : ∀ i, |(roots i).re| ≤ cap)
    (hRay : ∀ i, |(roots i).im| ≠ (slope : ℝ) * |(roots i).re - (x : ℝ)|) :
    rationalSplitConeCount q right x R slope =
      (univ.filter fun i => splittingCone right (x : ℝ) (slope : ℝ) (roots i)).card := by
  have hR' : 0 < (R : ℝ) := by linarith [abs_nonneg (x : ℝ)]
  unfold rationalSplitConeCount
  split_ifs with h
  · symm
    rw [Finset.card_eq_zero]
    apply Finset.filter_eq_empty_iff.mpr
    intro i _ he
    have hi := hRay i
    simp only [h, Rat.cast_zero, zero_mul] at hi
    apply hi
    unfold splittingCone at he
    rw [h, Rat.cast_zero, zero_mul] at he
    exact he.antisymm (abs_nonneg _)
  · have hγ' : 0 < (slope : ℝ) := hγ.lt_of_ne (fun he => h (Rat.cast_eq_zero.mp he.symm))
    let a : GaussianRational := ⟨x, 0⟩
    let b := rationalSplitVertex right (!right) x R slope
    let c := rationalSplitVertex right right x R slope
    let T := neffSplitTriangle right (x : ℝ) (R : ℝ) (slope : ℝ)
    have hT : (⟨GaussianRational.toComplex a, GaussianRational.toComplex b,
        GaussianRational.toComplex c⟩ : ContourTriangle) = T := by
      dsimp [a, b, c, T]
      rw [splitCenter_cast, rationalSplitVertex_cast, rationalSplitVertex_cast]
      rfl
    have harea : 0 < orientedSide T.first T.second T.third :=
      neffSplitTriangle_area_pos right (x : ℝ) hR' hγ'
    have havoid (i : ι) : T.Avoids (roots i) :=
      neffSplitTriangle_avoids right hx hR hγ (hbound i) (hRay i)
    have hcount := rationalTriangleTwiceCount_eq q a b c roots lead hlead hfac
      (by rw [← hT] at harea; exact harea) (fun i => hT.symm ▸ havoid i)
    rw [hT] at hcount
    have he :
        (univ.filter fun i => T.Inside (roots i)) =
          univ.filter fun i => splittingCone right (x : ℝ) (slope : ℝ) (roots i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact neffSplitTriangle_inside_iff_cone right hx hR hγ' (hbound i) (hRay i)
    change (rationalTriangleTwiceCount q a b c).toNat / 2 = _
    rw [hcount, he]
    omega


/-- Check vacancy and balance from exact counts on the two boundaries of the band. -/
noncomputable def rationalSplitBandPass (q : GaussianRational[X]) (x R low high : ℚ) : Bool :=
  rationalSplitRaysClear q x R low &&
    (rationalSplitRaysClear q x R high &&
      ([false, true] : List Bool).all fun side =>
        let first := rationalSplitConeCount q side x R low
        let last := rationalSplitConeCount q side x R high
        decide (first = last ∧ 24 * last ≤ 23 * q.natDegree))

/-- The finite tests accept exactly bands that avoid the roots and whose outer
cones have the required balance. -/
theorem rationalSplitBandPass_spec {ι : Type*} [Fintype ι] {q : GaussianRational[X]}
    (roots : ι → ℂ) (lead : ℂ) (hlead : lead ≠ 0)
    (hfac : q.map GaussianRational.toComplex = C lead * ∏ i, (X - C (roots i)))
    (hq : (q.map GaussianRational.toComplex).Separable)
    {x R low high : ℚ} {cap : ℝ} (hx : |(x : ℝ)| ≤ cap) (hR : 2 * cap < (R : ℝ))
    (hlo : 0 ≤ (low : ℝ)) (hband : (low : ℝ) < (high : ℝ)) (hbound : ∀ i, |(roots i).re| ≤ cap) :
    rationalSplitBandPass q x R low high = true ↔
      (∀ i, |(roots i).im| < (low : ℝ) * |(roots i).re - (x : ℝ)| ∨
        (high : ℝ) * |(roots i).re - (x : ℝ)| < |(roots i).im|) ∧
      ∀ side, 24 * (univ.filter fun i =>
        splittingCone side (x : ℝ) (high : ℝ) (roots i)).card ≤ 23 * Fintype.card ι := by
  have hhi := hlo.trans hband.le
  have hl := rationalSplitRaysClear_spec roots lead hlead hfac hq hx hR hlo hbound
  have hh := rationalSplitRaysClear_spec roots lead hlead hfac hq hx hR hhi hbound
  have hdeg : q.natDegree = Fintype.card ι := by
    have he : (q.map GaussianRational.toComplex).natDegree = q.natDegree :=
      natDegree_map_eq_of_injective GaussianRational.toComplex.injective q
    rw [← he, hfac, natDegree_mul (C_ne_zero.mpr hlead)
      (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (roots i)).ne_zero,
      natDegree_C, zero_add, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (roots i)]
    simp
  have hbool (side : Bool) : side ∈ ([false, true] : List Bool) := by cases side <;> simp
  simp only [rationalSplitBandPass, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, hl, hh]
  constructor
  · rintro ⟨h₀, h₁, hchecks⟩
    have hcast side : rationalSplitConeCount q side x R low =
        (univ.filter fun i => splittingCone side (x : ℝ) (low : ℝ) (roots i)).card :=
      rationalSplitConeCount_eq roots lead hlead hfac side hx hR hlo hbound h₀
    have hcast' side : rationalSplitConeCount q side x R high =
        (univ.filter fun i => splittingCone side (x : ℝ) (high : ℝ) (roots i)).card :=
      rationalSplitConeCount_eq roots lead hlead hfac side hx hR hhi hbound h₁
    have h (side : Bool) := hchecks side (hbool side)
    simp only [hcast, hcast', hdeg] at h
    exact ⟨vacantSlopeBand_of_equal_coneCounts roots hlo hband.le h₀ (fun side => (h side).1),
      fun side => (h side).2⟩
  · rintro ⟨hv, hb⟩
    have hRay (γ : ℝ) (h₀ : (low : ℝ) ≤ γ) (h₁ : γ ≤ (high : ℝ)) (i : ι) :
        |(roots i).im| ≠ γ * |(roots i).re - (x : ℝ)| :=
      (hv i).elim
        (fun hlo => (hlo.trans_le (mul_le_mul_of_nonneg_right h₀ (abs_nonneg _))).ne)
        (fun hhi => ((mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)).trans_lt hhi).ne')
    have hl := hRay low le_rfl hband.le
    have hh := hRay high hband.le le_rfl
    refine ⟨hl, hh, fun side _ => ?_⟩
    rw [rationalSplitConeCount_eq roots lead hlead hfac side hx hR hlo hbound hl,
      rationalSplitConeCount_eq roots lead hlead hfac side hx hR hhi hbound hh, hdeg]
    exact ⟨congrArg Finset.card (splittingCone_filters_eq_of_vacantBand roots side hlo hband hv),
      hb side⟩

end PolynomialSystems
