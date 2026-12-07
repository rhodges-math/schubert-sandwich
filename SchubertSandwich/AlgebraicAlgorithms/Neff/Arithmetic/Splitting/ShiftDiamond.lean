
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.BalancedDiamond

/-! # Geometry of the horizontal translate used in the balanced split -/

namespace PolynomialSystems

open Complex Finset
open scoped Classical ComplexConjugate

/-- Moving the real axis up by a given amount moves the roots down by that amount. -/
noncomputable def horizontalShiftRoot (height : ℝ) (root : ℂ) : ℂ :=
  root - (height : ℂ) * Complex.I

/-- Subtracting a purely imaginary shift preserves the real coordinate. -/
@[simp] theorem horizontalShiftRoot_re (height : ℝ) (root : ℂ) :
    (horizontalShiftRoot height root).re = root.re := by
  simp [horizontalShiftRoot, Complex.mul_re]

/-- The shift subtracts its height from the root’s imaginary coordinate. -/
@[simp] theorem horizontalShiftRoot_im (height : ℝ) (root : ℂ) :
    (horizontalShiftRoot height root).im = root.im - height := by
  simp [horizontalShiftRoot, Complex.mul_im]

/-- Shifting by at least the diamond's height puts all but a possible top vertex
strictly below the real line. Every upper root has a different, lower partner
outside the diamond under conjugation before the shift. -/
theorem horizontalShift_diamond_balance {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    (hinj : Function.Injective roots) (reflect : ι ≃ ι)
    (hconj : ∀ i, roots (reflect i) = conj (roots i))
    {center height slope shift : ℝ} (hh : 0 < height) (hs : 0 < slope) (hshift : height ≤ shift) :
    let inside := Finset.univ.filter fun i => inBalancedDiamond center height slope (roots i)
    let good := inside.filter fun i => (horizontalShiftRoot shift (roots i)).im < 0
    let upper := Finset.univ.filter fun i => 0 < (horizontalShiftRoot shift (roots i)).im
    inside.card ≤ good.card + 1 ∧
      2 * upper.card + good.card ≤ Fintype.card ι ∧
      ∀ i ∈ good,
        -(horizontalShiftRoot shift (roots i)).im ≤
          slope * ((roots i).re - (center - (height + shift) / slope)) ∧
        -(horizontalShiftRoot shift (roots i)).im ≤
          slope * ((center + (height + shift) / slope) - (roots i).re) := by
  classical
  let c := fun i : ι => (horizontalShiftRoot shift (roots i)).im < 0
  let inside := Finset.univ.filter fun i => inBalancedDiamond center height slope (roots i)
  let good := inside.filter c
  let upper := Finset.univ.filter fun i => 0 < (horizontalShiftRoot shift (roots i)).im
  change inside.card ≤ good.card + 1 ∧ 2 * upper.card + good.card ≤ _ ∧ _
  constructor
  · let top := inside.filter fun i => ¬ c i
    have htop (i : ι) (hi : i ∈ top) : (roots i).re = center ∧ (roots i).im = shift := by
      obtain ⟨hdiamond, hup⟩ := Finset.mem_filter.mp hi
      have hdiamond' := (Finset.mem_filter.mp hdiamond).2
      unfold inBalancedDiamond at hdiamond'
      have hup' : shift ≤ (roots i).im := by
        simpa only [c, horizontalShiftRoot_im, not_lt, sub_nonneg] using hup
      have hnn : 0 ≤ slope * |(roots i).re - center| := by positivity
      have him : (roots i).im = shift := by
        linarith [le_abs_self (roots i).im]
      have hc' : |(roots i).re - center| = 0 := by
        by_contra! hne
        have hp := mul_pos hs ((abs_nonneg _).lt_of_ne hne.symm)
        linarith [le_abs_self (roots i).im]
      exact ⟨sub_eq_zero.mp (abs_eq_zero.mp hc'), him⟩
    have hcard : top.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
      obtain ⟨hre, him⟩ := htop i hi
      obtain ⟨hre', him'⟩ := htop j hj
      exact hinj (Complex.ext (hre.trans hre'.symm) (him.trans him'.symm))
    have heq := Finset.card_filter_add_card_filter_not (s := inside) c
    change good.card + top.card = inside.card at heq
    omega
  constructor
  · let reflected := upper.map reflect.toEmbedding
    have hNeg (i : ι) (hi : i ∈ reflected) : (roots i).im < -shift := by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      have hpos := (Finset.mem_filter.mp hj).2
      rw [horizontalShiftRoot_im] at hpos
      change (roots (reflect j)).im < _
      rw [hconj, Complex.conj_im]
      linarith
    have hUpperGood : Disjoint upper good := by
      apply Finset.disjoint_left.mpr
      intro i hu hg
      exact (Finset.mem_filter.mp hu).2.not_gt (Finset.mem_filter.mp hg).2
    have hUpperReflect : Disjoint upper reflected := by
      apply Finset.disjoint_left.mpr
      intro i hu hr
      have h := (Finset.mem_filter.mp hu).2
      rw [horizontalShiftRoot_im] at h
      linarith [hNeg i hr]
    have hReflectGood : Disjoint reflected good := by
      apply Finset.disjoint_left.mpr
      intro i hr hg
      have hi := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
      unfold inBalancedDiamond at hi
      have hn : 0 ≤ slope * |(roots i).re - center| := by positivity
      linarith [hNeg i hr, neg_le_abs (roots i).im]
    have hBoth : Disjoint (upper ∪ reflected) good := by
      apply Finset.disjoint_left.mpr
      intro i hu hg
      rcases Finset.mem_union.mp hu with hu | hu
      · exact (Finset.disjoint_left.mp hUpperGood) hu hg
      · exact (Finset.disjoint_left.mp hReflectGood) hu hg
    have hcard := Finset.card_le_card (show upper ∪ reflected ∪ good ⊆ univ from
      Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hBoth, Finset.card_union_of_disjoint hUpperReflect,
      Finset.card_univ] at hcard
    change upper.card + (upper.map reflect.toEmbedding).card + good.card ≤ _ at hcard
    rw [Finset.card_map] at hcard
    omega
  · intro i hi
    have hD := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    unfold inBalancedDiamond at hD
    have hbase : slope * ((height + shift) / slope) = height + shift := by field_simp [hs.ne']
    simp only [horizontalShiftRoot_im]
    have hA := mul_le_mul_of_nonneg_left (neg_le_abs ((roots i).re - center)) hs.le
    have hB := mul_le_mul_of_nonneg_left (le_abs_self ((roots i).re - center)) hs.le
    have him := neg_le_abs (roots i).im
    constructor
    · calc
        _ ≤ height + shift + slope * ((roots i).re - center) := by linarith
        _ = _ := by linear_combination -hbase
    · calc
        _ ≤ height + shift - slope * ((roots i).re - center) := by linarith
        _ = _ := by linear_combination -hbase

end PolynomialSystems
