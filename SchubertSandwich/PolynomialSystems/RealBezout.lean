import SchubertSandwich.PolynomialSystems.RealComplex
import SchubertSandwich.PolynomialSystems.Bezout

/-! # The simple-root bound for real polynomial systems

The proved complex bound applies through the injective real-coordinate inclusion and
coefficient extension, which preserves the formal Jacobian and total degrees.
-/

namespace PolynomialSystems

open scoped Classical

variable {σ : Type*} [Fintype σ]

/-- The proved product-of-degrees bound also controls all simple roots of a real square system. -/
theorem real_simple_roots_finite_card_le {f : σ → MvPolynomial σ ℝ} {D : σ → ℕ}
    (hdegree : ∀ i, (f i).totalDegree ≤ D i) :
    {x | IsSimpleRoot f x}.Finite ∧ Nat.card {x | IsSimpleRoot f x} ≤ ∏ i, D i := by
  have hcomplexDegree : ∀ i, (complexifySystem f i).totalDegree ≤ D i := by
    intro i
    change ((f i).map (algebraMap ℝ ℂ)).totalDegree ≤ D i
    rw [totalDegree_complexify]
    exact hdegree i
  have hcomplex := simple_roots_finite_card_le hcomplexDegree
  let e : {x | IsSimpleRoot f x} → {z | IsSimpleRoot (complexifySystem f) z} :=
    fun x => ⟨fun i => (x.val i : ℂ), x.property.complexify⟩
  have hinjective : Function.Injective e := by
    intro x y hxy
    apply Subtype.ext
    exact real_coordinates_injective (congrArg Subtype.val hxy)
  let : Finite {z | IsSimpleRoot (complexifySystem f) z} := hcomplex.1.to_subtype
  let : Finite {x | IsSimpleRoot f x} := Finite.of_injective e hinjective
  exact ⟨Set.toFinite _, (Nat.card_le_card_of_injective e hinjective).trans hcomplex.2⟩

end PolynomialSystems
