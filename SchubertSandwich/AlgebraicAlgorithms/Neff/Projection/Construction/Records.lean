import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Construction.Leaves
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Factor
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Roots.IntegralRealRootList

/-! # The compacted split records are the coordinate approximants used for pairing -/

namespace RelativizedClasses

open Polynomial PolynomialSystems

/-- Reading the real coordinates of the occupied split slots yields the ordered integral real-root
approximation list. -/
theorem neffProjectionRecords_exact {p : Polynomial ℤ} (hp : p ≠ 0) (width precision : ℕ)
    (hWidth : ∀ j, |(p.coeff j : ℝ)| ≤ (2 : ℝ) ^ width)
    (records : Fin (neffProjectionSplitShape p width precision).leafCount → Option GaussianFraction)
    (hRecords : ∀ i, (records i).map (fun z => z.value.re) =
      (neffProjectionSplitShape p width precision).leaf (neffProjectionSplitSeed p hp) i) :
    (List.ofFn records).filterMap (fun z => z.map (fun r => r.value.re)) = neffIntegralRealRootList
      p width precision := by
  let s := neffProjectionSplitShape p width precision
  let seed := neffProjectionSplitSeed p hp
  have hValue : s.polynomial seed = neffProjectionFactor p :=
    (neffProjectionSplitSeed_spec hp width precision hWidth).2.1
  have h := s.filterMap_records seed records hRecords
  rw [h, hValue]
  rfl

end RelativizedClasses
