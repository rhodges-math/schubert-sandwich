import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Roots.IntegralRealRootList
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Height
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Bounds.PairPrecision

/-! # Parameters and coordinate coverage for the two integer projections -/

namespace PolynomialSystems

open Complex Polynomial
open scoped Polynomial

/-- The original degree supplies both Sylvester matrix dimensions. -/
noncomputable def neffCoordinateProjection (p : ℤ[X]) (coordinate : RootCoordinate) : ℤ[X] :=
  rootCoordinateResultant p p.natDegree coordinate

/-- A shared coefficient bound for the two determinant polynomials. -/
def neffCoordinateWidth (degree width : ℕ) : ℕ :=
  (degree + degree) ^ 2 + (degree * degree + width + 3 * degree) * (degree + degree)

/-- The common precision uses the weaker of the two separation bounds. -/
noncomputable def neffCoordinateSeparationBits (p : ℤ[X]) (width : ℕ) : ℕ :=
  let projWidth := neffCoordinateWidth p.natDegree width
  let bitBound := fun coordinate =>
    let q := neffCoordinateProjection p coordinate
    integerRootSeparationBits (neffProjectionFactor q).natDegree (integerMonicFactorCoefficientBits
      q.natDegree projWidth)
  max (bitBound .real) (bitBound .imag)

/-- Both coordinate arrays use the same guard precision for the acceptance test. -/
noncomputable def neffCoordinateGuard (p : ℤ[X]) (width precision : ℕ) : ℕ :=
  coordinateGuardPrecision p.natDegree width (neffCoordinateSeparationBits p width) precision

/-- The requested coordinate of a complex number. -/
def RootCoordinate.part (coordinate : RootCoordinate) (z : ℂ) : ℝ :=
  match coordinate with
  | .real => z.re
  | .imag => z.im

/-- Each projection is nonzero and its coefficients have the common bit bound. -/
theorem neffCoordinateProjection_bounded {p : ℤ[X]} (hp : p ≠ 0) (hn : 0 < p.natDegree)
    (width : ℕ) (hcoeff : ∀ i, |(p.coeff i : ℝ)| ≤ (2 : ℝ) ^ width) (coord : RootCoordinate) :
    neffCoordinateProjection p coord ≠ 0 ∧
      ∀ i, |((neffCoordinateProjection p coord).coeff i : ℝ)| ≤
        (2 : ℝ) ^ neffCoordinateWidth p.natDegree width :=
  ⟨rootCoordinateResultant_ne_zero p p.natDegree hn le_rfl (leadingCoeff_ne_zero.mpr hp) coord,
    rootCoordinateResultant_coeff_bits p p.natDegree width coord (fun j _ => hcoeff j)⟩

/-- Every source root contributes its indicated coordinate to the real-root set of
the corresponding determinant. -/
theorem neffCoordinateProjection_isRoot {p : ℤ[X]} (hp : p ≠ 0) (hn : 0 < p.natDegree)
    {z : ℂ} (hz : (p.map (Int.castRingHom ℂ)).IsRoot z) (coord : RootCoordinate) :
    ((neffCoordinateProjection p coord).map (Int.castRingHom ℝ)).IsRoot (coord.part z) := by
  have h : p.eval₂ (Int.castRingHom ℂ) z = 0 := by simpa only [IsRoot, eval_map] using hz
  let n := p.natDegree
  have hlead : p.coeff n ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have he : (rootCoordinateResultant p n coord).eval₂ (Int.castRingHom ℂ) (coord.part z : ℂ)
    = 0 := by
    cases coord
    · exact rootCoordinateResultant_eval_re p n hn le_rfl hlead z h
    · exact rootCoordinateResultant_eval_im p n hn le_rfl hlead z h
  change ((rootCoordinateResultant p n coord).map (Int.castRingHom ℝ)).eval (coord.part z) = 0
  apply Complex.ofReal_injective
  change Complex.ofRealHom (((rootCoordinateResultant p n coord).map (Int.castRingHom ℝ)).eval
    (coord.part z)) = 0
  rw [← Polynomial.eval_map_apply, Polynomial.map_map, eval_map]
  exact he

end PolynomialSystems
