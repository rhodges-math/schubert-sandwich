import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Factor.DepthKit
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Panel.BudgetDirectory

/-! # Factors layer: unary depth

The depth of `factorSchedule` is a polynomial in `q` and the bit sizes of the budget's Taylor order,
sample count and π precision; the degrees, counts and precisions themselves do not enter, except
through the compact `DirectoryNat` size of the Newton determinant. -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The contour moment's depth depends only on `q` and the three bank depths. -/
theorem fractionSplitMomentDepth_unary {q t p r o n den prec s pd pp : List Bool → ℕ}
    (hq : UnaryFn q)
    (ht : UnaryFn t) (hn : UnaryFn n) (hpd : UnaryFn pd) (side : Bool) :
    UnaryFn (fun x => (fractionSplitMomentSchedule (q x) (t x) (p x) (r x) (o x) (n x) (den x)
      (prec x) (s x)
      (pd x) (pp x) side).depth) := by
  cases side <;> factor_depth

/-- The contour moment of the Factors schedule, with the budget's own counts. -/
theorem factorContourMomentDepth_unary {q d r c m : List Bool → ℕ} (side : Bool) (hq : UnaryFn q)
    (hd : DirectoryNat d) (hr : DirectoryNat r) (hc : DirectoryNat c) (hm : DirectoryNat m) :
    UnaryFn (fun x => (factorContourMoment (q x) (d x) (r x) (c x) (m x) side).depth) := by
  have B : NeffPanelBudgetDirectory (fun x => factorBudget (d x) (r x) (c x) (m x)) := ⟨hd,
    hc, hr, hm⟩
  obtain ⟨hn, ht, hpi⟩ := B.bankDepths
  exact fractionSplitMomentDepth_unary (t := fun x => factorTermDepth (d x) (r x) (c x) (m x))
    (n := fun x => factorPanelDepth (d x) (r x) (c x) (m x))
    (pd := fun x => factorPiDepth (d x) (r x) (c x) (m x)) hq ht hn hpi side

/-- The structural part: given the contour moment and the Newton determinant size. -/
theorem factorSchedule_depth_of {q d k r c m : List Bool → ℕ} (side : Bool) (hq : UnaryFn q)
    (hC : UnaryFn (fun x => (factorContourMoment (q x) (d x) (r x) (c x) (m x) side).depth))
    (hk2 : DirectoryNat (fun x => (k x + 1) * 2)) :
    UnaryFn (fun x => (factorSchedule (q x) (d x) (k x) (r x) (c x) (m x) side).depth) := by
  factor_depth

/-- The Factors schedule has unary depth. -/
theorem factorSchedule_depth_unary {q d k r c m : List Bool → ℕ} (side : Bool) (hq : UnaryFn q)
    (hd : DirectoryNat d) (hk : DirectoryNat k) (hr : DirectoryNat r) (hc : DirectoryNat c)
    (hm : DirectoryNat m) :
    UnaryFn (fun x => (factorSchedule (q x) (d x) (k x) (r x) (c x) (m x) side).depth) :=
  factorSchedule_depth_of side hq (factorContourMomentDepth_unary side hq hd hr hc hm)
    ((hk.add (DirectoryNat.constant 1)).mul (DirectoryNat.constant 2))

end RelativizedClasses
