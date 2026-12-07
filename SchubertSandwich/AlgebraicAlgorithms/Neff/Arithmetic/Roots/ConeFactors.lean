
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Triangle
import SchubertSandwich.AlgebraicAlgorithms.Neff.Roots.FactorReconstruction

/-! # Real coefficient factors of conjugation-invariant cones -/

namespace PolynomialSystems

open Complex Polynomial Finset
open scoped Polynomial BigOperators Classical ComplexConjugate

/-- Conjugation preserves each cone about the real axis. -/
theorem splittingCone_conj (side : Bool) (x γ : ℝ) (z : ℂ) :
    splittingCone side x γ (conj z) ↔ splittingCone side x γ z := by
  simp [splittingCone]

/-- The monic product of a conjugation-invariant root family has real coefficients. -/
theorem rootProduct_coeff_im_zero {ι : Type*} [Fintype ι] (roots : ι → ℂ) (reflect : ι ≃ ι)
    (hconj : ∀ i, roots (reflect i) = conj (roots i)) (j : ℕ) :
    ((∏ i, (X - C (roots i))).coeff j).im = 0 := by
  let B := ∏ i, (X - C (roots i))
  have h : B.map (starRingEnd ℂ) = B := by
    simp only [B, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, ← hconj]
    exact reflect.prod_comp fun i => X - C (roots i)
  have hc : conj (B.coeff j) = B.coeff j := by
    simpa only [coeff_map] using congrArg (fun q : ℂ[X] => q.coeff j) h
  have hi := congrArg Complex.im hc
  rw [Complex.conj_im] at hi
  linarith

/-- The cone factor inherits conjugation symmetry from the full root family. -/
theorem coneRootProduct_coeff_im_zero {ι : Type*} [Fintype ι] (roots : ι → ℂ) (reflect : ι ≃ ι)
    (hconj : ∀ i, roots (reflect i) = conj (roots i)) (side : Bool) (x γ : ℝ) (j : ℕ) :
    ((∏ i ∈ univ with splittingCone side x γ (roots i), (X - C (roots i))).coeff j).im = 0 := by
  let S := fun i : ι => splittingCone side x γ (roots i)
  let equiv := reflect.subtypeEquiv (p := S) (q := S) fun i => by
    change splittingCone side x γ (roots i) ↔ splittingCone side x γ (roots (reflect i))
    rw [hconj, splittingCone_conj]
  rw [Finset.prod_subtype (p := S) _ (by simp [S])]
  exact rootProduct_coeff_im_zero (fun i : {i // S i} => roots i.val) equiv (fun i => hconj i.val) j

end PolynomialSystems
