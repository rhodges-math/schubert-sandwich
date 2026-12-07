import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.TestInterface
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSturm.CoreDirectory
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSturm.Depth

/-! # Tests layer: the Sturm core (`NeffSturmCore`)

`sturmCore q size` reads `remainderPairBits P Q`, shifts the head to `P + X ^ (size + 1) Q`, and
dispatches over `deg Q` to a fixed-degree arm: a parallel bank of Cramer rows (subresultant
denominators, numerators at `0, 1`, and the sign of every Cramer slot), a head arm, and a Boolean
part built from first-passing banks, word sums and the parallel sign-variation tree. No stage is
sequential in the degree. The word budget is `sturmBudget size bits ≤ 20 * (size + bits + 2) ^ 2`.
-/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

/-- The Sturm arithmetic width budget is bounded by twenty times the squared common size. -/
theorem sturmBudget_le (size bits : ℕ) : sturmBudget size bits ≤ 20 * (size + bits + 2) ^ 2 := by
  unfold sturmBudget remainderNumeratorBits remainderDeterminantBits
  nlinarith [Nat.zero_le size, Nat.zero_le bits, Nat.zero_le (size * bits)]

/-- The Sturm core is a uniform integer Sturm schedule. -/
theorem sturmCore_unit : IntegerSturmUnitSchedule sturmCore sturmBudget where
  directory hq hs := sturmCoreDirectory hq hs
  depth hq hs := sturmCoreDepth_unary hq hs
  literal _ _ := rfl
  result _ _ := le_of_eq rfl
  eval _ _ _ P Q hP hQ _ hPb hQb hbud t bit :=
    sturmCore_eval P Q hP hQ hPb hQb hbud t bit

/-- **The Sturm core of the Tests layer.** -/
theorem neffSturmCore : NeffSturmCore :=
  ⟨sturmCore, sturmBudget, 20, 2, sturmCore_unit, sturmBudget_le⟩

end RelativizedClasses
