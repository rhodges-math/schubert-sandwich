import SchubertSandwich.PolynomialSystems.Elimination.ContinuedSamplingSections
import SchubertSandwich.RealAlgebraicSets.Elimination.FiniteSamplingCoverage
import SchubertSandwich.PolynomialSystems.Elimination.ProjectOfChartSections
import SchubertSandwich.PolynomialSystems.Elimination.MultivariateMapDegree

/-! # Connected sign components project onto each fixed test stratum -/

namespace PolynomialSystems

open MvPolynomial Set

variable {T : Type*} [TopologicalSpace T] [FirstCountableTopology T] [PreconnectedSpace T]
variable {m n d b : ℕ}

/-- Over a connected base stratum of fixed projection tests, each connected
component of a fiber sign condition continues over the entire base stratum. -/
theorem connected_signComponent_projection_eq
    (g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ))
    (hd : 1 < d) (he : Even d) (hG : ∀ i, (g i).totalDegree ≤ d - 1)
    (base : T → Fin b → ℝ) (hBase : Continuous base)
    (hProfile : ∀ (s : SamplingShape m n d) (a : SamplingProjectionAddress m n d) (u v : T),
      samplingBaseEval (base u) (samplingProjectionTest g s a) = 0 ↔
        samplingBaseEval (base v) (samplingProjectionTest g s a) = 0)
    (signs : Fin m → SignType) (t : T) (x : Fin n → ℝ)
    (hx : ∀ i, SignType.sign (aeval x (samplingSpecialize g (base t) i)) = signs i) :
    let S : Set (T × (Fin n → ℝ)) :=
      {p | ∀ i, SignType.sign (aeval p.2 (samplingSpecialize g (base p.1) i)) = signs i}
    Prod.fst '' connectedComponentIn S (t, x) = univ := by
  let G : T → Fin m → MvPolynomial (Fin n) ℝ := fun u => samplingSpecialize g (base u)
  let P (s : SamplingShape m n d) (u : T) := sampleParameterPolynomial (G u) s
  let U (s : SamplingShape m n d) (u : T) := sampleChartCoordinates (G u) s
  have hBound (u : T) (i : Fin m) : (G u i).totalDegree ≤ d - 1 := by
    change (map (samplingBaseEval (base u)) (g i)).totalDegree ≤ _
    exact (totalDegree_map_le (samplingBaseEval (base u)) (g i)).trans (hG i)
  exact signComponent_projection_of_charts G (fun u i => (hBound u i).trans (Nat.sub_le _ _)) he P
    U signs
    (fun u y hy => exists_bounded_chart_in_signComponent (G u) signs hd he (hBound u) y hy)
    (fun s u r hr hDen =>
      exists_sampling_chart_section g base hBase s
        (fun v w a => zero_projection_profile_specialize g s a (base v) (base w) (hProfile s a v w))
        u r hr hDen) t x hx

end PolynomialSystems
