import SchubertSandwich.RealAlgebraicSets.Elimination.FiniteSamplingCoverage
import SchubertSandwich.PolynomialSystems.Elimination.SamplingFamilyCardinality
import SchubertSandwich.PolynomialSystems.Elimination.ContinuedSamplingSections
import SchubertSandwich.RealAlgebraicSets.Elimination.BlockSignInvariant

/-! # Evaluate a block by its finite table of chart samples -/

namespace PolynomialSystems

open MvPolynomial Set

variable {m n d : ℕ}

/-- The roots with a nonzero chart denominator give all usable samples of a shape. -/
noncomputable def samplingChartRoots (g : Fin m → MvPolynomial (Fin n) ℝ) (s : SamplingShape m n d)
    : Finset ℝ := by
  classical
  exact (sampleParameterPolynomial g s).roots.toFinset.filter (fun r => (sampleChartCoordinates g s
    none).eval r ≠ 0)

/-- Collect the points produced by every bounded chart, discarding duplicate values. -/
noncomputable def sampleBlockPoints (g : Fin m → MvPolynomial (Fin n) ℝ) (d : ℕ) : Finset
    (Fin n → ℝ) := by
  classical
  exact (Finset.univ : Finset (SamplingShape m n d)).biUnion
    (fun s => (samplingChartRoots g s).image (realChartPoint (sampleChartCoordinates g s)))

/-- Each connected component of each sign region contains a point in the finite table. -/
theorem exists_sampleBlockPoint_in_signComponent (g : Fin m → MvPolynomial (Fin n) ℝ)
    (hd : 1 < d) (he : Even d) (hG : ∀ i, (g i).totalDegree ≤ d - 1) (x : Fin n → ℝ) :
    ∃ y ∈ sampleBlockPoints g d,
      y ∈ connectedComponentIn {y | ∀ i, SignType.sign (aeval y (g i)) = SignType.sign (aeval x
        (g i))} x := by
  classical
  obtain ⟨s, r, hRoot, hDenom, hAt⟩ := exists_bounded_chart_in_signComponent g _ hd he hG x
    (fun _ => rfl)
  let P := sampleParameterPolynomial g s
  let U := sampleChartCoordinates g s
  have hp : P ≠ 0 := sampleParameter_ne_zero_of_denominator g s r hDenom
  refine ⟨realChartPoint U r, ?_, hAt⟩
  unfold sampleBlockPoints samplingChartRoots
  apply Finset.mem_biUnion.mpr
  refine ⟨s, Finset.mem_univ _, Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨?_, hDenom⟩, rfl⟩⟩
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hRoot)

/-- On each block, testing all the finite sample points gives the exact
existential and universal truth values. -/
theorem holds_iff_for_sampleBlockPoints (g : Fin m → MvPolynomial (Fin n) ℝ)
    (hd : 1 < d) (he : Even d) (hG : ∀ i, (g i).totalDegree ≤ d - 1)
    (truth : (Fin n → ℝ) → Prop)
    (hTruth : ConstantOnSignComponents (fun i x => aeval x (g i)) truth) (q : RealQuantifier) :
    q.holds truth ↔ match q with
      | .exists' => ∃ x ∈ sampleBlockPoints g d, truth x
      | .forall' => ∀ x ∈ sampleBlockPoints g d, truth x := by
  cases q with
  | exists' =>
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy, h⟩ := exists_sampleBlockPoint_in_signComponent g hd he hG x
      exact ⟨y, hy, (hTruth x y h).mp hx⟩
    · rintro ⟨x, _, hx⟩
      exact ⟨x, hx⟩
  | forall' =>
    constructor
    · exact fun h x _ => h x
    · intro h x
      obtain ⟨y, hy, hc⟩ := exists_sampleBlockPoint_in_signComponent g hd he hG x
      exact (hTruth x y hc).mpr (h y hy)

end PolynomialSystems
