import SchubertSandwich.PolynomialSystems.Elimination.MatchedRootMultiplicities

/-! # Common roots stay on the same matched branches when gcd degree is fixed -/

namespace PolynomialSystems

open Polynomial

private theorem gcd_mult_le_of_p_mult_eq {p₀ p q₀ q : Polynomial ℂ}
    (hp₀ : p₀ ≠ 0) (hp : p ≠ 0) (x₀ x : ℂ)
    (hP : p.rootMultiplicity x = p₀.rootMultiplicity x₀)
    (hQ : q₀ ≠ 0 → q₀.rootMultiplicity x₀ < p₀.rootMultiplicity x₀ →
      ((derivative^[q₀.rootMultiplicity x₀]) q).eval x ≠ 0) :
    (EuclideanDomain.gcd p q).rootMultiplicity x ≤ (EuclideanDomain.gcd p₀ q₀).rootMultiplicity x₀
      := by
  have hpBound := rootMultiplicity_le_rootMultiplicity_of_dvd hp (EuclideanDomain.gcd_dvd_left p
    q) x
  rw [hP] at hpBound
  by_cases h₀ : q₀ = 0
  · rw [h₀, EuclideanDomain.gcd_zero_right]
    exact hpBound
  · rw [rootMultiplicity_gcd_eq_min hp₀ h₀]
    apply le_min hpBound
    by_cases hlt : q₀.rootMultiplicity x₀ < p₀.rootMultiplicity x₀
    · have hEval := hQ h₀ hlt
      have hq : q ≠ 0 := by
        intro hz
        simp [hz, Function.iterate_fixed (map_zero derivative)] at hEval
      exact (rootMultiplicity_le_rootMultiplicity_of_dvd hq (EuclideanDomain.gcd_dvd_right _ _)
        x).trans
        (rootMultiplicity_le_of_deriv_ne_zero hEval)
    · exact hpBound.trans (le_of_not_gt hlt)

/-- If a matched root cannot gain multiplicity in the gcd, equality of total
gcd degrees makes all matched multiplicities equal. -/
theorem gcd_rootMultiplicity_eq_of_matching {p₀ p q₀ q : Polynomial ℂ}
    (hp₀ : p₀ ≠ 0) (hp : p ≠ 0)
    (e : p₀.roots.toFinset ≃ p.roots.toFinset)
    (hD : (EuclideanDomain.gcd p q).natDegree = (EuclideanDomain.gcd p₀ q₀).natDegree)
    (hP : ∀ a, p.rootMultiplicity (e a).val = p₀.rootMultiplicity a.val)
    (hQ : ∀ a, q₀ ≠ 0 → q₀.rootMultiplicity a.val < p₀.rootMultiplicity a.val →
      ((derivative^[q₀.rootMultiplicity a.val]) q).eval (e a).val ≠ 0)
    (a : p₀.roots.toFinset) :
    (EuclideanDomain.gcd p q).rootMultiplicity (e a).val =
      (EuclideanDomain.gcd p₀ q₀).rootMultiplicity a.val := by
  classical
  let l (b : p₀.roots.toFinset) := (EuclideanDomain.gcd p q).rootMultiplicity (e b).val
  let r (b : p₀.roots.toFinset) := (EuclideanDomain.gcd p₀ q₀).rootMultiplicity b.val
  have hLe (b : p₀.roots.toFinset) : l b ≤ r b :=
    gcd_mult_le_of_p_mult_eq hp₀ hp _ _ (hP b) (hQ b)
  have hSum : (∑ b, l b) = ∑ b, r b := by
    change (∑ b, (EuclideanDomain.gcd p q).rootMultiplicity (e b).val) = _
    rw [e.sum_comp (fun b => (EuclideanDomain.gcd p q).rootMultiplicity b.val)]
    rw [show (∑ b : p.roots.toFinset, (EuclideanDomain.gcd p q).rootMultiplicity b.val) =
        (EuclideanDomain.gcd p q).natDegree from by
      exact (Finset.sum_coe_sort _ (fun z : ℂ => (EuclideanDomain.gcd p q).rootMultiplicity
        z)).trans
        (sum_rootMultiplicity_of_dvd hp (EuclideanDomain.gcd_dvd_left _ _))]
    rw [hD]
    unfold r
    exact ((Finset.sum_coe_sort _ (fun z : ℂ => (EuclideanDomain.gcd p₀ q₀).rootMultiplicity
      z)).trans
      (sum_rootMultiplicity_of_dvd hp₀ (EuclideanDomain.gcd_dvd_left _ _))).symm
  change l a = r a
  apply le_antisymm (hLe a)
  by_contra! hlt
  have h := Finset.sum_lt_sum (fun b (_ : b ∈ Finset.univ) => hLe b)
    ⟨a, Finset.mem_univ _, hlt⟩
  exact (not_lt_of_ge hSum.ge) h

/-- The root of a test polynomial stays with the same root of the sampling
polynomial when the common multiplicity is preserved. -/
theorem isRoot_iff_of_gcd_multiplicity {p₀ p q₀ q : Polynomial ℂ}
    (hp₀ : p₀ ≠ 0) (hp : p ≠ 0) {x₀ x : ℂ} (hx₀ : p₀.IsRoot x₀) (hx : p.IsRoot x)
    (h : (EuclideanDomain.gcd p q).rootMultiplicity x =
      (EuclideanDomain.gcd p₀ q₀).rootMultiplicity x₀) :
    q.IsRoot x ↔ q₀.IsRoot x₀ := by
  have hg₀ : EuclideanDomain.gcd p₀ q₀ ≠ 0 :=
    fun e => hp₀ (zero_dvd_iff.mp (e ▸ EuclideanDomain.gcd_dvd_left _ _))
  have hg : EuclideanDomain.gcd p q ≠ 0 :=
    fun e => hp (zero_dvd_iff.mp (e ▸ EuclideanDomain.gcd_dvd_left _ _))
  calc
    q.IsRoot x ↔ p.IsRoot x ∧ q.IsRoot x := (and_iff_right hx).symm
    _ ↔ (EuclideanDomain.gcd p q).IsRoot x := isRoot_gcd_iff_isRoot_left_right.symm
    _ ↔ 0 < (EuclideanDomain.gcd p q).rootMultiplicity x := (rootMultiplicity_pos hg).symm
    _ ↔ 0 < (EuclideanDomain.gcd p₀ q₀).rootMultiplicity x₀ := by rw [h]
    _ ↔ (EuclideanDomain.gcd p₀ q₀).IsRoot x₀ := rootMultiplicity_pos hg₀
    _ ↔ p₀.IsRoot x₀ ∧ q₀.IsRoot x₀ := isRoot_gcd_iff_isRoot_left_right
    _ ↔ q₀.IsRoot x₀ := and_iff_right hx₀

end PolynomialSystems
