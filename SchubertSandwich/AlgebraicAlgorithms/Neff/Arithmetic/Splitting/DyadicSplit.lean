
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.ShiftedQuotients
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.BaseDimensions
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.SplittingCandidates

/-! # Balanced splitting from the finite list of dyadic shifts -/

namespace PolynomialSystems

open Complex Polynomial Finset
open scoped Polynomial BigOperators ComplexConjugate Classical

/-- Translate the argument by a pure imaginary dyadic height. -/
noncomputable def horizontalShiftPolynomial (q : ℂ[X]) (height : ℝ) : ℂ[X] :=
  q.comp (X + C ((height : ℂ) * Complex.I))

private theorem horizontalShiftPolynomial_prod {ι : Type*} [Fintype ι]
    (roots : ι → ℂ) (height : ℝ) :
    horizontalShiftPolynomial (∏ i, (X - C (roots i))) height =
      ∏ i, (X - C (horizontalShiftRoot height (roots i))) := by
  rw [horizontalShiftPolynomial, Polynomial.prod_comp]
  apply Finset.prod_congr rfl
  intro i _
  rw [sub_comp, X_comp, C_comp, horizontalShiftRoot, Polynomial.C_sub]
  ring

/-- The Cramer quotients of a dyadic translate provide the raw candidates. -/
noncomputable def dyadicShiftQuotientCandidates (q : ℂ[X]) (j : ℤ) : List ℝ :=
  let shifted := horizontalShiftPolynomial q ((2 : ℝ) ^ j)
  determinantLinearQuotientRoots (componentPolynomial shifted false) (componentPolynomial
    shifted true)

/-- One dyadic shift produces a quotient that, after translation, rounding and
the clearance move, balances both cones and lies strictly inside the radius cap. -/
theorem exists_dyadicShiftSplittingCandidate {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    (hinj : Function.Injective roots) (reflect : ι ≃ ι)
    (hconj : ∀ i, roots (reflect i) = conj (roots i))
    (hn : 21 ≤ Fintype.card ι) {p : ℝ[X]} (hp : IsCoprime p p.derivative)
    (hfac : p.map Complex.ofRealHom = ∏ i, (X - C (roots i)))
    {radius cap clearance : ℝ} (hclearance : 0 < clearance) (hradius : 0 ≤ radius)
    (hbound : ∀ i, ‖roots i‖ ≤ radius) (hslack : 16 * clearance ≤ cap - radius)
    (hsep : ∀ z w : ℂ, (p.map Complex.ofRealHom).eval z = 0 →
      (p.map Complex.ofRealHom).eval w = 0 → z ≠ w → 32 * clearance < ‖z - w‖)
    {first last : ℤ} (hj : first ≤ last)
    (hfirst : (2 : ℝ) ^ first ≤ 8 * clearance * (Fintype.card ι : ℝ)⁻¹)
    (hlast : ((Fintype.card ι : ℝ)⁻¹ + 1) * radius ≤ (2 : ℝ) ^ last) :
    ∃ j ∈ Finset.Icc first last, ∃ quotient ∈ dyadicShiftQuotientCandidates
      (p.map Complex.ofRealHom) j, ∃ x ∈ roundedSplittingCandidates p quotient
        ((Fintype.card ι : ℝ) * (2 : ℝ) ^ j) cap clearance,
      |x| < cap ∧ (∃ k : ℤ, x = (k : ℝ) * clearance) ∧
      (∀ side, (univ.filter fun i => splittingCone side x ((Fintype.card ι : ℝ)⁻¹)
        (roots i)).card ≤ Fintype.card ι - (Fintype.card ι / 24 + 1)) ∧
      ∀ z, (p.map Complex.ofRealHom).eval z = 0 → clearance < ‖(x : ℂ) - z‖ := by
  let n := Fintype.card ι
  let slope := (n : ℝ)⁻¹
  let quota := n / 24 + 1
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs : 0 < slope := inv_pos.mpr hnp
  have hs₁ : slope ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ n by omega))
  have hquota : 0 < quota := by dsimp [quota]; omega
  have hcapacity : 2 * (quota - 1) + 2 ≤ n := by dsimp [quota]; omega
  obtain ⟨center, height, hh, hheight, hcount, hbalance⟩ :=
    exists_balancedDiamond roots hinj hs hquota hcapacity hbound
  let inside := univ.filter fun i => inBalancedDiamond center height slope (roots i)
  change n - 2 * (quota - 1) ≤ inside.card at hcount
  have hlarge : 11 * n ≤ 12 * inside.card := by dsimp [quota] at hcount; omega
  have htwo : 1 < inside.card := by omega
  obtain ⟨i, hi, k, hk, hik⟩ := Finset.one_lt_card.mp htwo
  have hiD : inBalancedDiamond center height slope (roots i) := (Finset.mem_filter.mp hi).2
  have hkD : inBalancedDiamond center height slope (roots k) := (Finset.mem_filter.mp hk).2
  have hroot (i : ι) : (p.map Complex.ofRealHom).eval (roots i) = 0 := by
    rw [hfac, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hdist := hsep _ _ (hroot i) (hroot k) (fun h => hik (hinj h))
  let left := center - height / slope
  let right := center + height / slope
  have hdiameter := diamond_base_width_of_two_roots hh.le hs hs₁ hiD hkD
  change ‖roots i - roots k‖ ≤ 2 * (right - left) at hdiameter
  have hwidth : 16 * clearance ≤ right - left := by linarith
  have hlo : 8 * clearance * slope ≤ height := by
    have he : (height / slope) * slope = height := div_mul_cancel₀ _ hs.ne'
    have h := mul_lt_mul_of_pos_right (show 32 * clearance <
      4 * (height / slope) by dsimp [left, right] at hdiameter; linarith) hs
    simp only [mul_assoc, he] at h
    linarith
  obtain ⟨j, hjm, hjlo, hjhi⟩ := exists_dyadic_height hj
    (hfirst.trans hlo) (hheight.trans hlast)
  let shift := (2 : ℝ) ^ j
  have hshift : shift < 2 * height := by
    have he : shift = 2 * (2 : ℝ) ^ (j - 1) := by
      calc
        shift = (2 : ℝ) ^ ((j - 1) + 1) := by rw [sub_add_cancel]
        _ = _ := by rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
    rw [he]
    linarith
  obtain ⟨r, hr, hrBase⟩ := exists_shiftedQuotient_in_enlargedBase
    roots hinj reflect hconj hn hh hjhi hlarge
  have hr' : r ∈ dyadicShiftQuotientCandidates (p.map Complex.ofRealHom) j := by
    simpa only [dyadicShiftQuotientCandidates, hfac, horizontalShiftPolynomial_prod] using hr
  have hoffset : (n : ℝ) * shift = shift / slope := by simp [slope, div_eq_mul_inv, mul_comm]
  have ha : left ≤ (roots i).re := by
    have h := (abs_le.mp (diamond_coordinate_bounds hs hiD).2).1
    dsimp [left]
    linarith
  have hb : (roots i).re ≤ right := by
    have h := (abs_le.mp (diamond_coordinate_bounds hs hiD).2).2
    dsimp [right]
    linarith
  have hrCoord : |(roots i).re| ≤ radius := (Complex.abs_re_le_norm _).trans (hbound i)
  have hdiff : (n : ℝ) * shift < right - left := by
    have h := div_lt_div_of_pos_right hshift hs
    rw [hoffset]
    dsimp [left, right]
    rw [mul_div_assoc] at h
    linarith
  have hrLeft : left - (n : ℝ) * shift < r := by
    rw [hoffset]
    have h : center - (height + shift) / slope < r := hrBase.1
    rwa [add_div, sub_add_eq_sub_sub] at h
  have hrRight : r < right + (n : ℝ) * shift := by
    rw [hoffset]
    have h : r < center + (height + shift) / slope := hrBase.2
    rwa [add_div, ← add_assoc] at h
  have hsep' (z w : ℂ) (hz : (p.map Complex.ofRealHom).eval z = 0)
      (hw : (p.map Complex.ofRealHom).eval w = 0) (hn : z ≠ w) :
      3 * clearance < ‖z - w‖ := by linarith [hsep z w hz hw hn]
  obtain ⟨x, hx, hxl, hxr, hcap, hclear⟩ :=
    exists_roundedSplittingCandidate hp hclearance hradius hsep' hslack hwidth ha hb hrCoord
      hdiff hrLeft hrRight
  refine ⟨j, hjm, r, hr', x, hx, hcap, roundedSplittingCandidates_lattice _ _ _ _ _ hx, ?_, hclear⟩
  have hinterior : |x - center| < height / slope := by
    dsimp [left, right] at hxl hxr
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact hbalance x slope hinterior hs le_rfl

end PolynomialSystems
