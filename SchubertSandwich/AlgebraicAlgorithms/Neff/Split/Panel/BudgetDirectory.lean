import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Panel.Budget
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.DirectoryNatArithmetic

/-! # Compact description of the fixed numeric panel budget -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Polynomial arithmetic on degree and three precision fields determines every panel resource. -/
structure NeffPanelBudgetDirectory (budget : List Bool → NeffPanelBudget) : Prop where
  degree : DirectoryNat fun x => (budget x).degree
  clearanceBits : DirectoryNat fun x => (budget x).clearanceBits
  radiusBits : DirectoryNat fun x => (budget x).radiusBits
  matchingBits : DirectoryNat fun x => (budget x).matchingBits

namespace NeffPanelBudgetDirectory

private abbrev c := DirectoryNat.constant

variable {b : List Bool → NeffPanelBudget}

/-- Compute the positive denominator used for the geometric radius sequence. -/
theorem denominator (h : NeffPanelBudgetDirectory b) : DirectoryNat fun x => (b x).denominator :=
  (c 64).mul (h.degree.pow 2)

/-- Compute the dyadic starting radius exponent from the clearance. -/
theorem startBits (h : NeffPanelBudgetDirectory b) : DirectoryNat fun x => (b x).startBits :=
  h.clearanceBits.add (c 3)

/-- Compute the panel count for the geometric radius range. -/
theorem samples (h : NeffPanelBudgetDirectory b) : DirectoryNat fun x => (b x).samples :=
  h.denominator.mul (h.startBits.add (h.radiusBits.add (c 2)))

/-- Compute the radius bit bound used by the panel schedule. -/
theorem panelRadiusBits (h : NeffPanelBudgetDirectory b) : DirectoryNat fun x =>
    (b x).panelRadiusBits :=
  h.samples.add (c 4)

/-- Compute the absolute clearance exponent for the contour panels. -/
theorem panelClearanceBits (h : NeffPanelBudgetDirectory b) : DirectoryNat fun x =>
    (b x).panelClearanceBits :=
  h.startBits.add h.denominator

/-- Compute the root-factor coefficient width from the degree, radius and matching budgets. -/
theorem coefficientBits (h : NeffPanelBudgetDirectory b) : DirectoryNat fun x =>
    (b x).coefficientBits :=
  (h.degree.mul ((h.radiusBits.add h.matchingBits).add (c 1))).add (c 2)

/-- Compute the size bound for the contour moments. -/
theorem momentBits (h : NeffPanelBudgetDirectory b) : DirectoryNat fun x => (b x).momentBits :=
  (h.degree.add (h.panelRadiusBits.mul h.degree)).add (c 2)

/-- Compute the precision requested for the rational moment calculation. -/
theorem momentPrecision (h : NeffPanelBudgetDirectory b) : DirectoryNat fun x =>
    (b x).momentPrecision :=
  ((h.coefficientBits.add h.degree).add ((h.momentBits.add (c 1)).mul h.degree)).add (c 3)

/-- Compute the extra precision for the rational approximation of pi. -/
theorem piPrecision (h : NeffPanelBudgetDirectory b) : DirectoryNat fun x => (b x).piPrecision :=
  h.momentPrecision.add h.momentBits

/-- Compute the necessary Taylor order for each contour panel. -/
theorem taylorOrder (h : NeffPanelBudgetDirectory b) : DirectoryNat fun x => (b x).taylorOrder :=
  ((((h.degree.add (h.panelRadiusBits.mul h.degree)).add h.panelClearanceBits).add
    h.panelRadiusBits).add h.momentPrecision).add (c 1)

/-- Compute the final dyadic rounding precision for the factor coefficients. -/
theorem roundPrecision (h : NeffPanelBudgetDirectory b) : DirectoryNat fun x =>
    (b x).roundPrecision :=
  h.coefficientBits.add (c 1)

/-- The complete bank heights are unary in the compact shape, even when the panel counts are
large. -/
theorem bankDepths (h : NeffPanelBudgetDirectory b) :
    UnaryFn (fun x => ((b x).samples + 1).size) ∧
      UnaryFn (fun x => ((b x).taylorOrder + 1).size) ∧
      UnaryFn (fun x => ((b x).piPrecision + 2).size) :=
  ⟨(h.samples.add (c 1)).size_unary, (h.taylorOrder.add (c 1)).size_unary,
    (h.piPrecision.add (c 2)).size_unary⟩

end NeffPanelBudgetDirectory
end RelativizedClasses
