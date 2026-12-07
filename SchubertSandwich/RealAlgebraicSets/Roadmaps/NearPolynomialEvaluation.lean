import SchubertSandwich.RealAlgebraicSets.Roadmaps.FinitePolarInequalities

/-! # Polynomial evaluation at infinitesimally nearby points -/

namespace RealAlgebraicSets

open MvPolynomial PolynomialSystems

variable {K σ : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

/-- The values of the same field polynomial at infinitesimally nearby
coordinates are infinitesimally close. -/
theorem eval₂_infinitesimally_near_eval
    (hK : HasQuadraticFactors K) (p : MvPolynomial σ K)
    (x : σ → K) (z : σ → InfinitesimalField K)
    (hne : ∀ i, InfinitesimalOver (infinitesimalFieldConstant K)
      (z i - infinitesimalFieldConstant K (x i))) :
    InfinitesimalOver (infinitesimalFieldConstant K)
      (eval₂ (infinitesimalFieldConstant K) z p - infinitesimalFieldConstant K (eval x p)) := by
  let f := infinitesimalFieldConstant K
  have hb (i : σ) : BoundedOver f (z i) := by
    have h : BoundedOver f (z i - f (x i) + f (x i)) :=
      (hne i).bounded.add (BoundedOver.map (infinitesimalFieldConstant_strictMono K) (x i))
    simpa only [sub_add_cancel] using h
  let z₀ (i : σ) : boundedInfinitesimalSubring K := ⟨z i, hb i⟩
  let y := eval₂ (boundedInfinitesimalConstant K) z₀ p
  have hparts : (fun i => infinitesimalStandardPart hK (z₀ i)) = x :=
    funext fun i => infinitesimalStandardPart_eq_of_near hK (z₀ i) (x i) (hne i)
  have hpart : infinitesimalStandardPart hK y = eval x p := by
    dsimp only [y]
    rw [infinitesimalStandardPart_eval₂, hparts]
  have he : y.val = eval₂ f z p := (eval₂_infinitesimalConstant_bounded p z₀).symm
  intro t ht
  have h := infinitesimalStandardPart_spec hK y t ht
  rw [hpart] at h
  change |y.val - f (eval x p)| < f t at h
  rw [he] at h
  exact h

end RealAlgebraicSets
