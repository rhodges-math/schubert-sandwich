import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Factor.Correct
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Factor.Directory
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Factor.Depth

/-! # Factors layer: the interface `NeffFactorStep`

The schedule is `factorSchedule`, the word budget `factorWordBudget`, the child bit bound
`factorChildBits` (independent of `w`), with constant `1` and power `factorPower`. -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-- A uniform factor circuit computes the rounded child polynomial on either side of a valid
split. -/
theorem neffFactorStep : NeffFactorStep := by
  refine ⟨factorSchedule, factorWordBudget, factorChildBits, 1, factorPower,
    fun side hq hd hk hr hc hm => factorSchedule_dir side hq hd hk hr hc hm,
    fun side hq hd hk hr hc hm => factorSchedule_depth_unary side hq hd hk hr hc hm,
    factorWordBudget_le, factorChildBits_le, ?_⟩
  intro q d k r c m side
  refine ⟨factorSchedule_literalCount q d k r c m side, factorSchedule_resultCount q d k r
    c m side, ?_⟩
  intro b radius separation rec P w s z hr hc hm hguard hP hd2 hPd hrecv hrec hfits hsel
    hzv _ hzf hk hB
  subst hr hc hm
  exact factor_correct side b radius separation rec P w s z hguard hP hd2 hPd hrecv hrec hfits
    hsel hzv hzf hk hB

end RelativizedClasses
