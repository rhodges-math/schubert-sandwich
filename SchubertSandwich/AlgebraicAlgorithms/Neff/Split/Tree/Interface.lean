import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.HandoffBoundary
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.RecursionStep
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.LayerDirectory
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Carry.Packing

/-! # The node-step interface of the padded real split tree

The node step gives the records at the two children of an active split.

* `NeffNodeRecord degree bound rec P`: the common-denominator record `rec` represents the real
  polynomial `P`, with zero imaginary numerators, numerator degree at most `degree`, and all real
  numerators and the denominator below `2 ^ bound`.
* `NeffNodeStep`: a uniform family of child schedules maps the record of every Valid node to the
  records of its two padded children `neffPaddedChildren s.budget.split P`, in the shared format
  `scaledPolynomialRecordBits` of literal width `scaledPolynomialRecordWidth q`.

`TreeMain.lean` proves `neffRealSplitSchedule_of_nodeStep : NeffNodeStep →
NeffRealSplitSchedule`. -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-- A node record: the common-denominator record `rec` represents the rational polynomial `P`.
The real numerators read the coefficients of `P`, the imaginary numerators vanish, the numerator
degree is at most `degree`, and every real numerator and the denominator lie below `2 ^ bound`. -/
structure NeffNodeRecord (degree bound : ℕ) (rec : GaussianScaledPolynomial) (P : ℚ[X]) : Prop where
  /-- The record is real. -/
  imag_zero : ∀ j, (rec.numerator.coeff j).im = 0
  /-- The real coefficient words read the node polynomial. -/
  coeff_eq : ∀ j, (rec.readCoeff j).value.re = P.coeff j
  /-- The numerator fits the coefficient bank. -/
  natDegree_le : rec.numerator.natDegree ≤ degree
  /-- Every real numerator has fewer than `bound` magnitude bits. -/
  real_lt : ∀ j, (rec.numerator.coeff j).re.natAbs < 2 ^ bound
  /-- The denominator has fewer than `bound` bits. -/
  denominator_lt : rec.denominator < 2 ^ bound

/-- **The node step.** There are a word exponent `q` (a `UnaryFn` of the compact shape) and a
uniform family of child schedules (`LayerDirectory`, `UnaryFn` depth) with literal width
`scaledPolynomialRecordWidth q` and result width `2 * scaledPolynomialRecordWidth q`, and for each
shape a record bit budget `bound` with `s.inputBits ≤ bound < 2 ^ q`, such that the child schedule
maps the record of every Valid node `P` (under the budget's `Guard`) to the records of the two
padded children `neffPaddedChildren s.budget.split P` (left record first, then right record, as
`carryInputs`), and the children records satisfy the same invariant.

For `P.natDegree ≤ 1` the padded children are `(P, 1)`; otherwise they are `s.budget.split P`
(`NeffRecursionBudget.split_step` shows these are Valid again). The node circuit is expected to
detect the degree from the record and dispatch over it. -/
def NeffNodeStep : Prop :=
  ∃ (wordExponent : List Bool → ℕ) (child : List Bool → LayerSchedule),
    UnaryFn wordExponent ∧ LayerDirectory child ∧ UnaryFn (fun x => (child x).depth) ∧
    ∀ s : NeffRealSplitShape,
      let q := wordExponent s.encode
      let C := child s.encode
      ∃ (hLiteral : C.literalCount = scaledPolynomialRecordWidth q) (bound : ℕ),
        C.resultCount = 2 * scaledPolynomialRecordWidth q ∧
        0 < q ∧ s.budget.initialDegree < 2 ^ q ∧ s.inputBits ≤ bound ∧ bound < 2 ^ q ∧
        ∀ (radius separation : ℝ) (P : ℚ[X]) (rec : GaussianScaledPolynomial),
          s.budget.Guard radius separation → s.budget.Valid radius separation P →
          NeffNodeRecord s.budget.initialDegree bound rec P →
          ∃ left right : GaussianScaledPolynomial,
            NeffNodeRecord s.budget.initialDegree bound left
              (neffPaddedChildren s.budget.split P).1 ∧
            NeffNodeRecord s.budget.initialDegree bound right
              (neffPaddedChildren s.budget.split P).2 ∧
            ∀ i : Fin (2 * scaledPolynomialRecordWidth q),
              C.contents (fun k => scaledPolynomialRecordBits rec (Fin.cast hLiteral k))
                C.depth i.val =
                carryInputs (scaledPolynomialRecordBits left) (scaledPolynomialRecordBits right) i

end RelativizedClasses
