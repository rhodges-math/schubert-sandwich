
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.RegularShiftInterval
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Roots.ComponentFactors
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Arithmetic.QuotientList
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.ShiftDiamond

/-! # A Sturm quotient candidate from a horizontal shift of a balanced diamond -/

namespace PolynomialSystems

open Complex Polynomial Finset
open scoped Polynomial BigOperators ComplexConjugate Classical

private theorem neffSturmSecond_eq_of_natDegree_lt {u v : ℝ[X]}
    (h : v.natDegree < u.natDegree) : neffSturmSecond u v = v := by
  have hdeg := degree_lt_degree h
  simp [neffSturmSecond, hdeg.not_gt]

private theorem exists_quotient_of_nonreal_cluster {ι : Type*} [Fintype ι]
    (roots : ι → ℂ) {n : ℕ} (hn : 21 ≤ n) (hcard : Fintype.card ι ≤ n)
    (good : Finset ι) (hquota : 11 * n ≤ 12 * (good.card + 1))
    (hcap : 2 * (univ.filter fun i => 0 < (roots i).im).card + good.card ≤ n)
    (hnr : ∀ i, (roots i).im ≠ 0) {a b : ℝ} (hab : a < b)
    (hgood : ∀ i ∈ good, (roots i).im < 0 ∧
      -(roots i).im ≤ (n : ℝ)⁻¹ * ((roots i).re - a) ∧
      -(roots i).im ≤ (n : ℝ)⁻¹ * (b - (roots i).re)) :
    let q := ∏ i, (X - C (roots i))
    let u := componentPolynomial q false
    let v := componentPolynomial q true
    ∃ (pre tail : List ℝ[X]) (f g k : ℝ[X]),
      sturmSeq u v = pre ++ f :: g :: k :: tail ∧ f.natDegree = g.natDegree + 1 ∧
        ∃ x ∈ Set.Ioo a b, (f / g).IsRoot x := by
  let q := ∏ i, (X - C (roots i))
  let u := componentPolynomial q false
  let v := componentPolynomial q true
  have hmonic : q.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hqdeg : q.natDegree = Fintype.card ι := by
    change (∏ i, (X - C (roots i))).natDegree = _
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (roots i))]
    simp
  have hpositive : 0 < q.natDegree := by
    have hsize := good.card_le_univ
    omega
  have hudeg : u.natDegree = q.natDegree := monicRealComponent_natDegree hmonic
  have hvdeg : v.natDegree < u.natDegree :=
    hudeg ▸ monicImagComponent_natDegree_lt hmonic hpositive
  have hu : u ≠ 0 := fun h => by simp [h] at hudeg; omega
  have hv := neffSturmSecond_eq_of_natDegree_lt hvdeg
  let z := fun t : ℝ => q.eval (t : ℂ)
  have hz (t : ℝ) : z t ≠ 0 := by
    simp only [z, q, eval_prod, eval_sub, eval_X, eval_C]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _ he
    have h := congrArg Complex.im (sub_eq_zero.mp he)
    simp at h
    exact hnr i h.symm
  have hvar := large_horizontalSturmVariation_drop (q := q) roots 1 one_ne_zero
    (by simp [q]) hn hab.le good hnr hgood hquota hcap
  change n + 5 < 2 * (sturmVariation u (neffSturmSecond u v) a -
    sturmVariation u (neffSturmSecond u v) b) at hvar
  have hdrop : u.natDegree + 5 < 2 * (sturmVariation u (neffSturmSecond u v) a -
    sturmVariation u (neffSturmSecond u v) b) := by omega
  have hc : Continuous z := q.continuous.comp Complex.continuous_ofReal
  have hr (t : ℝ) : (z t).re = u.eval t := by simp [z, u, componentPolynomial_eval]
  have hi (t : ℝ) : (z t).im = v.eval t := by simp [z, v, componentPolynomial_eval]
  have h := exists_linear_sturm_quotient_of_margin hu (by rwa [hv]) hc hr hi hab (hz a) (hz b) hdrop
  rw [hv] at h
  exact h

private theorem mem_quotientRoots_of_real_factor {p q d : ℝ[X]} (hd : d ≠ 0)
    (hdeg : q.natDegree < p.natDegree) {pre tail : List ℝ[X]} {f g k : ℝ[X]}
    (hrows : sturmSeq p q = pre ++ f :: g :: k :: tail)
    (hdrop : f.natDegree = g.natDegree + 1) {x : ℝ} (hx : (f / g).IsRoot x) :
    x ∈ determinantLinearQuotientRoots (d * p) (d * q) := by
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hdeg
  have hq : q ≠ 0 := by
    rintro rfl
    have hlen := congrArg List.length hrows
    simp [sturmSeq_zero_right, hp] at hlen
    omega
  have hfMem : f ∈ sturmSeq p q := by simp [hrows]
  have hgMem : g ∈ sturmSeq p q := by simp [hrows]
  have hf : f ≠ 0 := ne_zero_of_mem_sturmSeq hfMem
  have hg : g ≠ 0 := ne_zero_of_mem_sturmSeq hgMem
  have hm : sturmSeq (d * p) (d * q) =
      pre.map (d * ·) ++ (d * f) :: (d * g) :: (d * k) :: tail.map (d * ·) := by
    rw [sturmSeq_mul_left hd, hrows, List.map_append]
    rfl
  apply mem_linearQuotientRoots_of_adjacent (mul_ne_zero hd hp) (mul_ne_zero hd hq)
    (by rw [natDegree_mul hd hq, natDegree_mul hd hp]; omega) hm
    (by rw [natDegree_mul hd hf, natDegree_mul hd hg]; omega)
  rwa [polynomial_quotient_cancel_common_factor _ _ _ hd hg]

private theorem shifted_product_factor {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    (realIndices : Finset ι) (hreal : ∀ i, i ∈ realIndices ↔ (roots i).im = 0) :
    (∏ i, (X - C (roots i))) =
      (∏ i ∈ realIndices, (X - C (roots i).re)).map Complex.ofRealHom *
        (∏ i : {i // i ∉ realIndices}, (X - C (roots i))) := by
  classical
  rw [Polynomial.map_prod, ← Finset.prod_subtype (univ.filter fun i => i ∉ realIndices)
    (by simp) (fun i => X - C (roots i))]
  have hre : (∏ i ∈ realIndices, ((X - C (roots i).re).map Complex.ofRealHom)) =
      ∏ i ∈ realIndices, (X - C (roots i)) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Polynomial.map_sub, map_X, map_C]
    congr 2
    exact Complex.ext (by simp) (by simp [(hreal i).mp hi])
  rw [hre, ← Finset.prod_filter_mul_prod_filter_not univ (· ∈ realIndices)]
  simp

/-- Shifting to at least the diamond height supplies a determinant quotient
root in the open enlarged base. Roots lying on the shifted axis contribute a
common real factor to the two component polynomials. -/
theorem exists_shiftedQuotient_in_enlargedBase {ι : Type*} [Fintype ι]
    (roots : ι → ℂ) (hinj : Function.Injective roots) (reflect : ι ≃ ι)
    (hconj : ∀ i, roots (reflect i) = conj (roots i))
    (hn : 21 ≤ Fintype.card ι) {center height shift : ℝ}
    (hh : 0 < height) (hs : height ≤ shift)
    (hquota : 11 * Fintype.card ι ≤ 12 *
      (univ.filter fun i => inBalancedDiamond center height ((Fintype.card ι : ℝ)⁻¹)
        (roots i)).card) :
    let slope := (Fintype.card ι : ℝ)⁻¹
    let q := ∏ i, (X - C (horizontalShiftRoot shift (roots i)))
    ∃ x ∈ determinantLinearQuotientRoots
      (componentPolynomial q false) (componentPolynomial q true),
      x ∈ Set.Ioo (center - (height + shift) / slope) (center + (height + shift) / slope) := by
  classical
  let n := Fintype.card ι
  let slope := (n : ℝ)⁻¹
  let r := fun i => horizontalShiftRoot shift (roots i)
  let axis := univ.filter fun i => (r i).im = 0
  let a := center - (height + shift) / slope
  let b := center + (height + shift) / slope
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by exact lt_of_lt_of_le (by decide) hn)
  have hsp : 0 < slope := inv_pos.mpr hnp
  have hwidth : 0 < (height + shift) / slope := div_pos (by linarith) hsp
  have hab : a < b := by dsimp [a, b]; linarith
  let interior := univ.filter fun i => inBalancedDiamond center height slope (roots i)
  let good := interior.filter fun i => (r i).im < 0
  let upper := univ.filter fun i => 0 < (r i).im
  obtain ⟨hgood, hupper, hdist⟩ :=
    horizontalShift_diamond_balance (slope := slope) roots hinj reflect hconj hh hsp hs
  change interior.card ≤ good.card + 1 at hgood
  change 2 * upper.card + good.card ≤ n at hupper
  change ∀ i ∈ good, -(r i).im ≤ slope * ((roots i).re - a) ∧
    -(r i).im ≤ slope * (b - (roots i).re) at hdist
  have haxis (i : ι) : i ∈ axis ↔ (r i).im = 0 := by simp [axis]
  let nr := fun i : {i // i ∉ axis} => r i
  have hnr (i : {i // i ∉ axis}) : (nr i).im ≠ 0 := fun h => i.property ((haxis i).mpr h)
  let good' := good.subtype fun i => i ∉ axis
  let upper' := univ.filter fun i => 0 < (nr i).im
  have hgsub : good'.card = good.card := by
    rw [Finset.card_subtype, filter_true_of_mem]
    intro i hi hbad
    exact (Finset.mem_filter.mp hi).2.ne ((haxis i).mp hbad)
  have hsub : upper'.card = upper.card := by
    have hem : (upper.subtype fun i => i ∉ axis) = upper' := by
      ext i
      simp [upper, upper', nr]
    rw [← hem, Finset.card_subtype, filter_true_of_mem]
    intro i hi hbad
    exact (Finset.mem_filter.mp hi).2.ne' ((haxis i).mp hbad)
  have hq' : 11 * n ≤ 12 * (good'.card + 1) := by
    change 11 * n ≤ 12 * interior.card at hquota
    omega
  have hcap' : 2 * upper'.card + good'.card ≤ n := by omega
  have hdist' (i : {i // i ∉ axis}) (hi : i ∈ good') : (nr i).im < 0 ∧
      -(nr i).im ≤ (n : ℝ)⁻¹ * ((nr i).re - a) ∧
      -(nr i).im ≤ (n : ℝ)⁻¹ * (b - (nr i).re) := by
    have him : i.val ∈ good := by simpa only [good', Finset.mem_subtype] using hi
    have h := hdist _ him
    exact ⟨(Finset.mem_filter.mp him).2, by simpa [nr, r, slope] using h⟩
  obtain ⟨pre, tail, f, g, k, hrows, hdrop, x, hx, hroot⟩ :=
    exists_quotient_of_nonreal_cluster nr hn (Fintype.card_subtype_le (· ∉ axis))
      good' hq' hcap' hnr hab hdist'
  let q := ∏ i, (X - C (nr i))
  let d := ∏ i ∈ axis, (X - C (r i).re)
  have hd : d ≠ 0 :=
    (monic_prod_of_monic axis (fun i => X - C (r i).re) fun i _ => monic_X_sub_C (r i).re).ne_zero
  have hmonic : q.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hqdeg : q.natDegree = Fintype.card {i // i ∉ axis} := by
    change (∏ i, (X - C (nr i))).natDegree = _
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (nr i))]
    simp
  have hpositive : 0 < q.natDegree := by
    have hsize := good'.card_le_univ
    omega
  have hdeg : (componentPolynomial q true).natDegree < (componentPolynomial q false).natDegree := by
    rw [monicRealComponent_natDegree hmonic]
    exact monicImagComponent_natDegree_lt hmonic hpositive
  change ∃ x ∈ determinantLinearQuotientRoots
    (componentPolynomial (∏ i, (X - C (r i))) false)
    (componentPolynomial (∏ i, (X - C (r i))) true), x ∈ Set.Ioo a b
  rw [shifted_product_factor r axis haxis, componentPolynomial_real_mul,
    componentPolynomial_real_mul]
  exact ⟨x, mem_quotientRoots_of_real_factor hd hdeg hrows hdrop hroot, hx⟩

end PolynomialSystems
