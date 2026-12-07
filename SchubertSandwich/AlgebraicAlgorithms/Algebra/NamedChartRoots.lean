import SchubertSandwich.AlgebraicAlgorithms.Algebra.ChartSampleTruth
import SchubertSandwich.AlgebraicAlgorithms.Algebra.ThomSignLookup

/-! # Chart addresses with Thom signs name every usable sample -/

namespace PolynomialSystems

open MvPolynomial Polynomial

variable {m n d : ℕ}

/-- A chart and a Thom sign row together identify a sample in one block. -/
abbrev SamplingRootName (m n d : ℕ) :=
  SamplingShape m n d × (Fin (sampleFactorBound n d + 1) → SignType)

/-- The real interpretation retains all roots at their original chart addresses. -/
abbrev UsableChartRoot (g : Fin m → MvPolynomial (Fin n) ℝ) (d : ℕ) :=
  Σ s : SamplingShape m n d, {r // r ∈ samplingChartRoots g s}

/-- Name a usable root by its chart address and its Thom code for the chart parameter polynomial. -/
noncomputable def UsableChartRoot.name (g : Fin m → MvPolynomial (Fin n) ℝ) (r : UsableChartRoot
    g d) :
    SamplingRootName m n d :=
  (r.1, rootThomCode (sampleParameterPolynomial g r.1) (sampleFactorBound n d) r.2.val)

/-- Evaluate the chart coordinates at the usable parameter root. -/
noncomputable def UsableChartRoot.point (g : Fin m → MvPolynomial (Fin n) ℝ) (r : UsableChartRoot
    g d) :
    Fin n → ℝ :=
  realChartPoint (sampleChartCoordinates g r.1) r.2.val

/-- The names enumerate precisely the points used for the quantifier test. -/
theorem mem_sampleBlockPoints_iff_chartRoot (g : Fin m → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) : x ∈ sampleBlockPoints g d ↔ ∃ r : UsableChartRoot g d, r.point g = x := by
  classical
  constructor
  · intro hx
    obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨⟨s, ⟨t, ht⟩⟩, rfl⟩
  · rintro ⟨⟨s, t, ht⟩, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩

end PolynomialSystems
