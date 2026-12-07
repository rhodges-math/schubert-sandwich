import SchubertSandwich.PolynomialSystems.Elimination.ProjectiveCertificate
import SchubertSandwich.PolynomialSystems.Elimination.HomogeneousScaling

/-! # Generic absence of zeros at infinity in a polynomial family -/

namespace PolynomialSystems

open MvPolynomial

variable {R S σ : Type*} [CommSemiring R] [CommSemiring S]

/-- Applying a coefficient map commutes with taking an exact homogeneous component. -/
theorem map_homogeneousComponent (f : R →+* S) (d : ℕ) (p : MvPolynomial σ R) :
    map f (homogeneousComponent d p) = homogeneousComponent d (map f p) := by
  ext e
  simp only [coeff_map, coeff_homogeneousComponent]
  split <;> simp

variable {K ι : Type*} [Field K] [IsAlgClosed K] [Fintype σ] [Fintype ι]

/-- The parameter values at which the leading forms can have a nonzero common zero
are excluded by a polynomial that is one at a regular base. -/
theorem exists_infinity_exception_polynomial (F : ι → MvPolynomial σ (Polynomial K))
    (d : ι → ℕ) (base : K)
    (hbase : ∀ x : σ → K, (∀ i,
      aeval x (homogeneousComponent (d i) (specializePolynomial base (F i))) = 0) → x = 0) :
    ∃ q : Polynomial K, q.eval base = 1 ∧ ∀ t, q.eval t ≠ 0 →
      ∀ v : Option σ → K, v none = 0 →
        (∀ i, aeval v (homogenizeAt (d i) (specializePolynomial t (F i))) = 0) → v = 0 := by
  let leading := fun i => homogeneousComponent (d i) (F i)
  have hlead (t : K) (i : ι) : specializePolynomial t (leading i) =
      homogeneousComponent (d i) (specializePolynomial t (F i)) :=
    map_homogeneousComponent _ _ _
  have hhom (t : K) (i : ι) : (specializePolynomial t (leading i)).IsHomogeneous (d i) := by
    rw [hlead]
    exact homogeneousComponent_isHomogeneous _ _
  have hzero : MvPolynomial.zeroLocus K
      (Ideal.span (Set.range (fun i => specializePolynomial base (leading i)))) ⊆
      ({0} : Set (σ → K)) := by
    intro x hx
    apply Set.mem_singleton_iff.mpr
    apply hbase x
    intro i
    rw [← hlead]
    exact hx _ (Ideal.subset_span (Set.mem_range_self i))
  obtain ⟨q, hq, hgood⟩ := exists_projective_exception_polynomial leading d hhom base hzero
  refine ⟨q, hq, fun t ht v hdenom hv => ?_⟩
  let x := fun i => v (some i)
  have hshape : v = projectiveLift 0 x := by
    funext j
    cases j with
    | none => exact hdenom
    | some j => rfl
  have hx : x = 0 := hgood t ht x (fun i => by
    rw [hlead, ← aeval_homogenizeAt_infinity, ← hshape]
    exact hv i)
  rw [hshape, hx]
  funext j
  cases j <;> rfl

end PolynomialSystems
