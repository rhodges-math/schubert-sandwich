
import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.RationalContourSigns
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Arithmetic.DeterminantSigns

/-! # Exact contour counts from rational matrix evaluations -/

namespace PolynomialSystems

open Complex Polynomial Finset
open scoped Polynomial BigOperators Classical

/-- The variation on one side uses only rational arithmetic and determinant tests. -/
noncomputable def rationalContourVariation (q : GaussianRational[X])
    (a b : GaussianRational) (t : ℚ) : ℕ :=
  let w := rationalLinePolynomial q a b
  let u := rationalComponentPolynomial w false
  let v := rationalComponentPolynomial w true
  let start := if u.degree < v.degree then determinantPolynomialRemainder v u else v
  signVariation (determinantSturmSignListInitial u start t)

/-- The exact rational tests return Neff's signed variation on the complex side. -/
theorem rationalContourVariation_eq (q : GaussianRational[X]) (a b : GaussianRational) (t : ℚ) :
    rationalContourVariation q a b t = neffSegmentVariation (q.map GaussianRational.toComplex)
      (GaussianRational.toComplex a) (GaussianRational.toComplex b) t := by
  dsimp only [rationalContourVariation, neffSegmentVariation]
  rw [determinantSturmSignListInitial_eq, determinantPolynomialRemainder_eq,
    orderedSturmSignList_ratCast]
  split_ifs with h
  · have he := neffSturmSecond_ratCast (rationalComponentPolynomial (rationalLinePolynomial
    q a b) false)
      (rationalComponentPolynomial (rationalLinePolynomial q a b) true)
    rw [ite_eq_left h] at he
    rw [he, rationalComponentPolynomial_map, rationalComponentPolynomial_map,
      rationalLinePolynomial_map]
    rfl
  · have he := neffSturmSecond_ratCast (rationalComponentPolynomial (rationalLinePolynomial
    q a b) false)
      (rationalComponentPolynomial (rationalLinePolynomial q a b) true)
    rw [ite_eq_right h] at he
    rw [he, rationalComponentPolynomial_map, rationalComponentPolynomial_map,
      rationalLinePolynomial_map]
    rfl

/-- Three rational variation increments compute twice the number of contained roots. -/
noncomputable def rationalTriangleTwiceCount (q : GaussianRational[X])
    (a b c : GaussianRational) : ℤ :=
  let delta := fun s t => (rationalContourVariation q s t 1 : ℤ) - rationalContourVariation q s t 0
  delta a b + delta b c + delta c a

/-- The rational matrix count equals the exact enclosed count on any
counterclockwise triangle whose boundary misses the roots. -/
theorem rationalTriangleTwiceCount_eq {ι : Type*} [Fintype ι] (q : GaussianRational[X])
    (a b c : GaussianRational) (roots : ι → ℂ) (lead : ℂ) (hlead : lead ≠ 0)
    (hfac : q.map GaussianRational.toComplex = C lead * ∏ i, (X - C (roots i)))
    (harea : 0 < orientedSide (GaussianRational.toComplex a) (GaussianRational.toComplex b)
      (GaussianRational.toComplex c))
    (havoid : ∀ i, (⟨GaussianRational.toComplex a, GaussianRational.toComplex b,
       GaussianRational.toComplex c⟩ : ContourTriangle).Avoids (roots i)) :
    rationalTriangleTwiceCount q a b c =
      2 * ((univ.filter fun i => (⟨GaussianRational.toComplex a, GaussianRational.toComplex b,
        GaussianRational.toComplex c⟩ : ContourTriangle).Inside (roots i)).card : ℤ) := by
  have h := (⟨GaussianRational.toComplex a, GaussianRational.toComplex b,
    GaussianRational.toComplex c⟩ : ContourTriangle).twice_rootCount_eq_variations
      harea (q.map GaussianRational.toComplex) roots lead hlead hfac havoid
  simpa only [rationalTriangleTwiceCount, rationalContourVariation_eq, Rat.cast_zero,
    Rat.cast_one] using h

end PolynomialSystems
