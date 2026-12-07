import SchubertSandwich.RealAlgebraicSets.Roadmaps.SampleRootPerturbation
import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableParameterFamilies

/-! # The standard part of a connected infinitesimal band -/

namespace RealAlgebraicSets

open Set PolynomialSystems MvPolynomial

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] {n : ℕ}

/-- Taking coordinatewise standard parts preserves an old polynomial
level when the height differs from that level infinitesimally. -/
theorem eval_eq_of_infinitesimal_level (hK : HasQuadraticFactors K)
    (p : MvPolynomial (Fin n) K) (x : Fin n → K) (z : Fin n → InfinitesimalField K) (c : K)
    (hnear : ∀ i, InfinitesimalOver (infinitesimalFieldConstant K) (z i - infinitesimalFieldConstant
      K (x i)))
    (hval : InfinitesimalOver (infinitesimalFieldConstant K)
      (eval₂ (infinitesimalFieldConstant K) z p - infinitesimalFieldConstant K c)) :
    eval x p = c := by
  let f := infinitesimalFieldConstant K
  have hb (i : Fin n) : BoundedOver f (z i) := by
    have h : BoundedOver f (z i - f (x i) + f (x i)) :=
      (hnear i).bounded.add (BoundedOver.map (infinitesimalFieldConstant_strictMono K) (x i))
    simpa only [sub_add_cancel] using h
  let z₀ (i : Fin n) : boundedInfinitesimalSubring K := ⟨z i, hb i⟩
  let v := eval₂ (boundedInfinitesimalConstant K) z₀ p
  have hv : v.val = eval₂ f z p := (eval₂_infinitesimalConstant_bounded p z₀).symm
  have he : InfinitesimalOver f (v.val - f c) := hv.symm ▸ hval
  have h := infinitesimalStandardPart_eq_of_near hK v c he
  have hx : (fun i => infinitesimalStandardPart hK (z₀ i)) = x :=
    funext fun i => infinitesimalStandardPart_eq_of_near hK (z₀ i) (x i) (hnear i)
  simpa only [v, infinitesimalStandardPart_eval₂, hx] using h

end RealAlgebraicSets
