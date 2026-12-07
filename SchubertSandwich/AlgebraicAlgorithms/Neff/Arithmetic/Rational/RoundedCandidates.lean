
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.SplittingCandidates
import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.RationalContourSigns
import Mathlib.Data.Rat.Floor

/-! # Exact rational rounding and the local clearance move -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

/-- The dyadic grid points around the rational floor index. -/
def rationalNeighboringGridPoints (cell point : ℚ) : List ℚ :=
  let index : ℤ := ⌊point / cell⌋
  [index - 2, index - 1, index, index + 1, index + 2].map fun k : ℤ => (k : ℚ) * cell

/-- The rational floor produces the same grid list under real casting. -/
theorem rationalNeighboringGridPoints_map (cell point : ℚ) :
    (rationalNeighboringGridPoints cell point).map (fun t : ℚ => (t : ℝ)) =
      neighboringGridPoints cell point := by
  unfold rationalNeighboringGridPoints neighboringGridPoints
  push_cast [List.map_map, Function.comp_def, ← Rat.cast_div]
  simp only [Rat.floor_cast]

/-- Run the sign comparisons and local grid move on rational data. -/
noncomputable def rationalMoveSplittingPoint (p : ℚ[X]) (x clearance : ℚ) : ℚ :=
  if p.eval x = 0 then x - 2 * clearance
  else if p.eval x * p.eval (x + clearance) ≤ 0 then x - clearance
  else if p.eval x * p.eval (x - clearance) ≤ 0 then x + clearance
  else x

/-- Signs and all coordinate updates are preserved by rational casting. -/
theorem rationalMoveSplittingPoint_cast (p : ℚ[X]) (x clearance : ℚ) :
    (rationalMoveSplittingPoint p x clearance : ℝ) =
      moveSplittingPoint (p.map (Rat.castHom ℝ)) x clearance := by
  have he (t : ℚ) : (p.map (Rat.castHom ℝ)).eval (t : ℝ) = (↑(p.eval t) : ℝ) :=
    Polynomial.eval_map_apply (Rat.castHom ℝ) t
  unfold rationalMoveSplittingPoint moveSplittingPoint
  rw [← Rat.cast_add, ← Rat.cast_sub, he, he, he, ← Rat.cast_mul, ← Rat.cast_mul]
  simp only [Rat.cast_eq_zero, Rat.cast_nonpos]
  split_ifs <;> push_cast <;> rfl

/-- Combine translations, clipping, rational floor rounding and the clearance move. -/
noncomputable def rationalRoundedSplittingCandidates (p : ℚ[X]) (point offset cap clearance : ℚ) :
    List ℚ :=
  (([point, point + offset, point - offset].flatMap fun t =>
    rationalNeighboringGridPoints (2 * clearance) (min cap (max (-cap) t))).map
      fun t => rationalMoveSplittingPoint p t clearance)

/-- The rational candidate generator realizes every point in the analytic list. -/
theorem rationalRoundedSplittingCandidates_map (p : ℚ[X]) (point offset cap clearance : ℚ) :
    (rationalRoundedSplittingCandidates p point offset cap clearance).map (fun t : ℚ => (t : ℝ)) =
      roundedSplittingCandidates (p.map (Rat.castHom ℝ)) point offset cap clearance := by
  unfold rationalRoundedSplittingCandidates roundedSplittingCandidates
  simp only [List.map_map, Function.comp_def, rationalMoveSplittingPoint_cast,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append]
  have hgrid (z : ℚ) :
      List.map (fun t : ℚ => moveSplittingPoint (p.map (Rat.castHom ℝ)) t clearance)
          (rationalNeighboringGridPoints (2 * clearance) z) =
        (neighboringGridPoints (2 * (clearance : ℝ)) z).map
          (fun t => moveSplittingPoint (p.map (Rat.castHom ℝ)) t clearance) := by
    calc
      _ = ((rationalNeighboringGridPoints (2 * clearance) z).map (fun t : ℚ => (t : ℝ))).map
          (fun t => moveSplittingPoint (p.map (Rat.castHom ℝ)) t clearance) := by
        simp only [List.map_map, Function.comp_def]
      _ = _ := by
        rw [rationalNeighboringGridPoints_map]
        push_cast
        rfl
  rw [hgrid, hgrid, hgrid]
  push_cast
  rfl

end PolynomialSystems
