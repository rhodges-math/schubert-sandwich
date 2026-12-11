# Statements of the paper and their Lean counterparts

Each statement of *A Schubert Sandwich: #P-Hardness and Conditional Completeness* (Reuven Hodges
and Hanzhang Yin, 2026), [arXiv:2612.11453](https://arxiv.org/abs/2612.11453), with its status and the Lean declarations that formalize it,
in the order of the paper.
The index covers every theorem, proposition, lemma, corollary, construction, example and remark
of the paper, the displayed equations its proofs cite, the definitions and claims made in its
prose, and the standard results it recalls. Numbers are those printed in the paper, and labels
are its LaTeX labels; a statement without a number is given with its section. A short note
follows a statement whose Lean statement or proof differs from the paper. Paths are relative to
the repository root.

| Statement | Label | Status |
| --- | --- | --- |
| Schubert structure constants (Section 1.1) | — | formalized |
| Monk inputs and single-cycle Pieri inputs (Section 1.1) | — | formalized |
| The class $\\#\mathrm{P}$ (Section 1.1) | — | formalized |
| The class $\mathrm{GapP}$ (Section 1.1) | — | formalized |
| Panova's unary Littlewood–Richardson theorem (Section 1.2) | — | not formalized |
| Metric reductions (Section 1.2) | — | formalized |
| $3$-CNF formulas and $\\#\mathrm{SAT}$ (Section 1.2) | — | formalized |
| Theorem 1.1 | `thm:low-bits` | formalized |
| Parsimonious reductions and $\mathrm{RP}$ (Section 1.2) | — | not formalized |
| The class $\oplus\mathrm{P}$ and SchubertOdd (Section 1.2) | — | formalized |
| Corollary 1.2 | `cor:schubert-odd` | formalized |
| SchubertOdd is in $\oplus\mathrm{P}$ (Section 1.2) | — | formalized |
| No parsimonious reduction to the permanent (Section 1.2) | — | formalized |
| Theorem 1.3 | `thm:hardness` | formalized |
| Turing hardness through interval permanents (Section 1.2) | — | formalized |
| The class $\mathrm{BP}\cdot\\#\mathrm{P}$ (Section 1.3) | — | formalized |
| Theorem 1.4 (a common-witness $\mathrm{BP}\cdot\\#\mathrm{P}$ sandwich) | `thm:sandwich` | formalized |
| Theorem 1.7 (exact counting with one $\mathrm{NP}$ query) | `cor:oracle-counting` | formalized |
| The problem SchubertThreshold (Section 1.3) | — | formalized |
| Corollary 1.8 | `cor:threshold` | formalized |
| Zimand's hypothesis (Section 1.4) | — | formalized |
| Applications of Zimand's hypothesis (Section 1.4) | — | not formalized |
| The hierarchy of hardness hypotheses (Section 1.4) | — | not formalized |
| Korten and Santhanam's $\mathsf{SH}(\mathrm{NP},1)$ (Section 1.4) | — | formalized |
| Theorem 1.9 | `thm:conditional-zimand` | formalized |
| Interval allocations (Section 2) | — | formalized |
| Exactly-one constraints (Section 2.1) | — | formalized |
| Construction 2.1 | `con:constraint-multigraph` | formalized |
| Example 2.2 | `ex:constraint-multigraph` | formalized |
| Lemma 2.3 | `lem:sat-orientations` | formalized |
| Lemma 2.4 | `lem:sat-allocations` | formalized |
| Equation (2.5) | `eq:allocation-product` | formalized |
| Equation (2.6) | `eq:orientation-product` | formalized |
| The interval endpoint word (Section 2.2) | — | formalized |
| Equation (2.7) | `eq:site-layout` | formalized |
| Equation (2.8) | `eq:cut-spacing` | formalized |
| Example 2.9 | `ex:interval-endpoint-word` | formalized |
| Lemma 2.10 | `lem:spaced-cuts` | formalized |
| Macdonald's block-sum formula (Section 2.2) | — | formalized |
| The Bruhat cover criterion (Section 2.2) | — | formalized |
| Equation (2.11) | `eq:two-box-column-pieri` | formalized |
| Lemma 2.12 | `lem:sat-cycle` | formalized |
| Equation (2.13) | `eq:sat-values` | formalized |
| Equation (2.14) | `eq:sat-cycle` | formalized |
| Equation (2.15) | `eq:sat-backward-chain` | formalized |
| Equation (2.16) | `eq:sat-relative-sequence` | formalized |
| Equation (2.17) | `eq:sat-last-swaps` | formalized |
| Interval matrices (Section 2.3) | — | formalized |
| Equation (2.18) | `eq:monk-rule` | formalized |
| Lemma 2.19 | `lem:interval-schubert` | formalized |
| The permanent as a 3-CNF count (Section 2.3) | — | formalized |
| Labeled places (Section 2.3) | — | formalized |
| Equation (2.20) | `eq:allocation-permanent` | formalized |
| Zero-one permanent completeness (Section 2.3) | — | formalized |
| Monk inputs are in $\\#\mathrm{P}$ (Section 2.3) | — | formalized |
| Low bits and integer permanents (Section 2.3) | — | not formalized |
| Haar measure (Section 3) | — | formalized |
| Unitary frames of flags (Section 3) | — | formalized |
| The incidence space (Section 3.1) | — | formalized |
| Lemma 3.1 | `lem:intersection-count` | formalized |
| Generic translates are transverse (Section 3.1) | — | formalized |
| Haar-almost every unitary pair is general (Section 3.1) | — | formalized |
| Equation (3.2) | `eq:fiber-flags` | formalized |
| The parametrization $\mathrm{par}$ (Section 3.1) | — | formalized |
| Equation (3.3) | `eq:sc-rotation` | formalized |
| Equation (3.4a) | `eq:word-matrices` | formalized |
| Equation (3.4b) | `eq:compact-map` | formalized |
| Lemma 3.5 | `lem:word-coordinates` | formalized |
| Bott–Samelson images (Section 3.1) | — | formalized |
| Springer's multiplication rule (Section 3.1) | — | formalized |
| Lemma 3.7 | `lem:incidence-par` | formalized |
| The Schubert evaluation map (Section 3.1) | — | formalized |
| Lemma 3.8 | `lem:compact` | formalized |
| Boundary faces and critical values (Section 3.1) | — | formalized |
| Hermitian coordinates (Section 3.2) | — | formalized |
| Equation (3.9) | `eq:target-map` | formalized |
| Equation (3.10) | `eq:hermitian-inverse` | formalized |
| Equation (3.11) | `eq:target-box` | formalized |
| Lemma 3.12 | `lem:branch-alternatives` | formalized |
| Equation (3.13) | `eq:hermitian-pair-bound` | formalized |
| Equation (3.14) | `eq:eigenvector-contribution` | formalized |
| Corollary 3.15 | `cor:real-fiber-count` | formalized |
| Derivative conventions (Section 3.3) | — | formalized |
| Lemma 3.16 | `lem:bounds` | formalized |
| Corollary 3.17 | `cor:max-norm-bounds` | formalized |
| Dyadic points (Section 3.3) | — | formalized |
| Lemma 3.18 | `lem:dyadic-evaluation` | formalized |
| Sine and cosine to b bits (Section 3.3) | — | formalized |
| Lemma 3.19 | `lem:cap` | formalized |
| Cubes of the subdivision (Section 4.1) | — | formalized |
| Equation (4.1) | `eq:source-mesh` | formalized |
| Equation (4.2) | `eq:mesh-choice` | formalized |
| Lemma 4.3 | `lem:cube-affine-approximation` | formalized |
| Equation (4.5) | `eq:conditioning` | formalized |
| Equation (4.6) | `eq:inverse-sets` | formalized |
| Lemma 4.7 | `lem:contraction` | formalized |
| Equation (4.8) | `eq:affine-solution-error` | formalized |
| Equation (4.9) | `eq:slab-normal` | formalized |
| The deterministic slab normal (Section 4.1) | — | formalized |
| Equation (4.10) | `eq:outer` | formalized |
| Outer sets enclose the image (Section 4.1) | — | formalized |
| Retained cubes (Section 4.1) | — | formalized |
| Lemma 4.11 | `lem:cube-cutoff` | formalized |
| Equation (4.12) | `eq:cube-image-window` | formalized |
| Equation (4.13) | `eq:witness-predicates` | formalized |
| Lemma 4.14 | `lem:pointwise` | formalized |
| Seed and witness strings (Section 5.1) | — | formalized |
| Equation (5.1) | `eq:seed-center` | formalized |
| Reduced expressions (Section 5.1) | — | formalized |
| Lemma 5.2 | `lem:discrepancy-intervals` | formalized |
| Inequality (I1) | `eq:discrepancy-outer-slab` | formalized |
| Inequalities (I2) | `eq:discrepancy-signed-rows` | formalized |
| Inequality (I3) | `eq:discrepancy-largest-row` | formalized |
| Equation (5.3) | `eq:discrepancy-affine-inverse` | formalized |
| Equation (5.4) | `eq:discrepancy-signed-row-bound` | formalized |
| Short descriptions and the decoder (Section 5.1) | — | formalized |
| Lemma 5.5 | `lem:discrepancy-encoding` | formalized |
| Equation (5.6) | `eq:description-length` | formalized |
| The input encoding (Section 5.2) | — | formalized |
| The two predicates (Section 5.2) | — | formalized |
| Equation (5.7) | `eq:binary-witness-tests` | formalized |
| Degenerate inputs (Section 5.2) | — | formalized |
| Remark 5.8 | `rem:schubert-advice` | formalized |
| The seed map (Section 5.3) | — | formalized |
| The doubling map (Section 5.3) | — | formalized |
| The failure record (Section 5.3) | — | formalized |
| The reverse walk (Section 5.3) | — | formalized |
| Equation (6.1) | `eq:conditional-exceptional` | formalized |
| Lemma 6.2 | `lem:conditional-persistence` | formalized |
| Lemma 6.3 | `lem:conditional-exact` | formalized |
| Equation (6.4) | `eq:conditional-shift-scale` | formalized |
| Equation (6.5) | `eq:conditional-cube-enclosure` | formalized |
| Zimand's circuit lower bound (Section 6.1) | — | formalized |
| Lemma 6.6 | `lem:conditional-index` | formalized |
| Proposition 6.7 | `prop:conditional-selection` | formalized |
| Equation (6.8) | `eq:conditional-circuit-upper` | formalized |
| Equation (6.9) | `eq:conditional-verifier-count` | formalized |
| The parsimonious Cook–Levin theorem (Section 6.1) | — | formalized |
| Equation (6.10) | `eq:conditional-angle` | formalized |
| Equation (6.11) | `eq:conditional-angle-phase` | formalized |
| The box parametrization (Section 6.2) | — | formalized |
| Choosing a box point and a normal (Section 6.2) | — | formalized |
| Equation (6.12) | `eq:normal` | formalized |
| Equation (6.13) | `eq:conditional-face-normal` | formalized |
| Admissible normals (Section 6.2) | — | formalized |
| Lemma 6.14 | `lem:box` | formalized |
| Equation (6.17) | `eq:interval-coordinate` | formalized |
| Equation (6.18) | `eq:conditional-constraint-polynomial` | formalized |
| Milnor's bound (Section 6.2) | — | formalized |
| The geodesic diameter theorem (Section 6.2) | — | formalized |
| Equation (6.19) | `eq:conditional-path-differential` | formalized |
| Equation (6.20) | `eq:conditional-endpoint-estimate` | formalized |
| Equation (6.21) | `eq:conditional-component-length` | formalized |
| Equation (6.22a) | `eq:conditional-spacing-box` | formalized |
| Equation (6.22b) | `eq:conditional-spacing-width` | formalized |
| Equation (6.23) | `eq:target` | formalized |
| The tolerance $\tau$ (Section 6.3) | — | formalized |
| Equation (6.24) | `eq:conditional-target-in-box` | formalized |
| Choosing the domain, the normal and the bins (Section 6.3) | — | formalized |
| Equation (6.25) | `eq:conditional-normal-intervals` | formalized |
| The pivot (Section 6.3) | — | formalized |
| The prefix intervals and the component $C\_{\min}$ (Section 6.3) | — | formalized |
| Equation (6.26) | `eq:conditional-prefix-intervals` | formalized |
| Oracle machines and bit requests (Section 6.3) | — | formalized |
| Lemma 6.27 | `lem:conditional-endpoint` | formalized |
| Quadratic encoding of arithmetic (Section 6.3) | — | formalized |
| Equation (6.27a) | `eq:conditional-midpoint-bit` | formalized |
| Renegar's quantifier elimination (Section 6.3) | — | formalized |
| Equation (6.27b) | `eq:conditional-elimination-bounds` | formalized |
| Root approximation (Section 6.3) | — | formalized |
| Circuit evaluation in small space (Section 6.3) | — | formalized |
| Equation (6.28) | `eq:conditional-block-length` | formalized |
| Equation (6.29) | `eq:gap` | formalized |
| Lemma 6.30 | `lem:conditional-rounding` | formalized |
| Lemma 6.32 | `lem:conditional-sequence-count` | formalized |
| Lemma 6.34 | `lem:conditional-table-bit` | formalized |
| Proposition A.1 | `prop:conditional-selection-shnp` | formalized |
| Equation (A.2) | `eq:shnp-cover` | formalized |

## Statements

### Schubert structure constants (Section 1.1)

Status: **formalized**

Here $c^w\_{u,v}$ is defined as the generic number of points of $g\_1X\_{w\_0u}\cap g\_2X\_{w\_0v}\cap g\_3X\_w$, whose terms are translates of $X^u$, $X^v$, $X^{w\_0w}$ by $w\_0$, and it is proved equal to the coefficient of $\mathfrak S\_w$ in $\mathfrak S\_u\mathfrak S\_v$. The cohomology ring of $\mathrm{Fl}(n)$ and Borel's presentation are not formalized.

- `SchubertIntersections.polynomialCoefficient_spec` ([SchubertSandwich/SchubertIntersections/PolynomialCoefficientSpec.lean](../SchubertSandwich/SchubertIntersections/PolynomialCoefficientSpec.lean))
- `SchubertIntersections.schubertCoefficient_eq_structureConst` ([SchubertSandwich/SchubertIntersections/PolynomialCoefficients.lean](../SchubertSandwich/SchubertIntersections/PolynomialCoefficients.lean))
- `SchubertPolynomial.structureConst` ([SchubertSandwich/SchubertPolynomials/Products/Constants.lean](../SchubertSandwich/SchubertPolynomials/Products/Constants.lean))
- `SchubertIntersections.schubertCoefficient_spec` ([SchubertSandwich/SchubertIntersections/CoefficientSpec.lean](../SchubertSandwich/SchubertIntersections/CoefficientSpec.lean))
- `SchubertIntersections.schubertCoefficient` ([SchubertSandwich/SchubertIntersections/Coefficient.lean](../SchubertSandwich/SchubertIntersections/Coefficient.lean))
- `SchubertIntersections.genericIntersectionCount` ([SchubertSandwich/SchubertIntersections/GenericCount.lean](../SchubertSandwich/SchubertIntersections/GenericCount.lean))
- `SchubertIntersections.schubertCoefficient_of_not_balanced` ([SchubertSandwich/SchubertIntersections/Coefficient.lean](../SchubertSandwich/SchubertIntersections/Coefficient.lean))
- `SchubertIntersections.schubertIntersectionSet.card_coefficient` ([SchubertSandwich/SchubertIntersections/Coefficient.lean](../SchubertSandwich/SchubertIntersections/Coefficient.lean))
- `SchubertIntersections.schubertCoefficient_framed_count` ([SchubertSandwich/SchubertIntersections/FramedIntersections.lean](../SchubertSandwich/SchubertIntersections/FramedIntersections.lean))
- `SchubertIntersections.framedSchubertIntersectionEquiv` ([SchubertSandwich/SchubertIntersections/FramedIntersections.lean](../SchubertSandwich/SchubertIntersections/FramedIntersections.lean))
- `SchubertIntersections.schubertIntersectionCard_eq_on_good` ([SchubertSandwich/SchubertIntersections/GenericCount.lean](../SchubertSandwich/SchubertIntersections/GenericCount.lean))
- `SchubertIntersections.genericIntersectionCount_spec` ([SchubertSandwich/SchubertIntersections/GenericCount.lean](../SchubertSandwich/SchubertIntersections/GenericCount.lean))
- `SchubertIntersections.isPathConnected_goodParameters` ([SchubertSandwich/SchubertIntersections/GoodConnectedness.lean](../SchubertSandwich/SchubertIntersections/GoodConnectedness.lean))
- `FlagVarieties.FlagScheme` ([SchubertSandwich/FlagVarieties/Flag/Basic.lean](../SchubertSandwich/FlagVarieties/Flag/Basic.lean))
- `FlagVarieties.FlagScheme.action` ([SchubertSandwich/FlagVarieties/Flag/Action.lean](../SchubertSandwich/FlagVarieties/Flag/Action.lean))
- `FlagVarieties.FlagScheme.classify` ([SchubertSandwich/FlagVarieties/Flag/Basic.lean](../SchubertSandwich/FlagVarieties/Flag/Basic.lean))
- `FlagVarieties.FlagScheme.orbitMap` ([SchubertSandwich/FlagVarieties/Flag/Action.lean](../SchubertSandwich/FlagVarieties/Flag/Action.lean))
- `FlagVarieties.FlagScheme.orbitMapAt` ([SchubertSandwich/FlagVarieties/Schubert/Basic.lean](../SchubertSandwich/FlagVarieties/Schubert/Basic.lean))
- `FlagVarieties.FlagScheme.standardRingFlag` ([SchubertSandwich/FlagVarieties/Flag/Basic.lean](../SchubertSandwich/FlagVarieties/Flag/Basic.lean))
- `FlagVarieties.FlagScheme.toSpec` ([SchubertSandwich/FlagVarieties/Flag/Basic.lean](../SchubertSandwich/FlagVarieties/Flag/Basic.lean))
- `FlagVarieties.Foundations.FieldFlags.transport` ([SchubertSandwich/FlagVarieties/Foundations/Flags/Field.lean](../SchubertSandwich/FlagVarieties/Foundations/Flags/Field.lean))
- `FlagVarieties.Foundations.QuotientCharts.QuotientFlagFamily` ([SchubertSandwich/FlagVarieties/Foundations/Schemes/QuotientFlagFamily.lean](../SchubertSandwich/FlagVarieties/Foundations/Schemes/QuotientFlagFamily.lean))
- `FlagVarieties.Foundations.QuotientCharts.QuotientFlagFamily.matrixTransport` ([SchubertSandwich/FlagVarieties/Foundations/Schemes/QuotientFlagMatrixTransport.lean](../SchubertSandwich/FlagVarieties/Foundations/Schemes/QuotientFlagMatrixTransport.lean))
- `FlagVarieties.Foundations.QuotientCharts.coordinateRingFlagBaseChange` ([SchubertSandwich/FlagVarieties/Foundations/Schemes/FlagCoordinateBaseChange.lean](../SchubertSandwich/FlagVarieties/Foundations/Schemes/FlagCoordinateBaseChange.lean))
- `FlagVarieties.Foundations.QuotientCharts.globalQuotientFlagMorphism` ([SchubertSandwich/FlagVarieties/Foundations/Schemes/GlobalQuotientFlagClassification.lean](../SchubertSandwich/FlagVarieties/Foundations/Schemes/GlobalQuotientFlagClassification.lean))
- `FlagVarieties.Foundations.QuotientCharts.globalQuotientFlagUniversalIso` ([SchubertSandwich/FlagVarieties/Foundations/Schemes/GlobalQuotientFlagClassification.lean](../SchubertSandwich/FlagVarieties/Foundations/Schemes/GlobalQuotientFlagClassification.lean))
- `FlagVarieties.Foundations.QuotientCharts.selectedFlagChartPointMap` ([SchubertSandwich/FlagVarieties/Foundations/Schemes/SelectedFlagChartPointMaps.lean](../SchubertSandwich/FlagVarieties/Foundations/Schemes/SelectedFlagChartPointMaps.lean))
- `FlagVarieties.Foundations.QuotientCharts.selectedFlagMatrixAction` ([SchubertSandwich/FlagVarieties/Foundations/Schemes/SelectedFlagMatrixAction.lean](../SchubertSandwich/FlagVarieties/Foundations/Schemes/SelectedFlagMatrixAction.lean))
- `FlagVarieties.Foundations.QuotientCharts.selectedFlagUniversalQuotient` ([SchubertSandwich/FlagVarieties/Foundations/Schemes/SelectedFlagUniversalQuotient.lean](../SchubertSandwich/FlagVarieties/Foundations/Schemes/SelectedFlagUniversalQuotient.lean))
- `FlagVarieties.Foundations.QuotientCharts.selectedFlagUniversalTarget` ([SchubertSandwich/FlagVarieties/Foundations/Schemes/SelectedFlagUniversalQuotient.lean](../SchubertSandwich/FlagVarieties/Foundations/Schemes/SelectedFlagUniversalQuotient.lean))
- `FlagVarieties.Foundations.RingFlag.ofMatrix` ([SchubertSandwich/FlagVarieties/Foundations/Flags/RingMatrixFlag.lean](../SchubertSandwich/FlagVarieties/Foundations/Flags/RingMatrixFlag.lean))
- `FlagVarieties.Foundations.RingFlag.toFieldFlag` ([SchubertSandwich/FlagVarieties/Foundations/Flags/Ring.lean](../SchubertSandwich/FlagVarieties/Foundations/Flags/Ring.lean))
- `Schubert.FinPermutation.length` ([SchubertSandwich/FlagVarieties/TypeA/Permutations/Basic.lean](../SchubertSandwich/FlagVarieties/TypeA/Permutations/Basic.lean))
- `Schubert.Geometry.CompleteFlag` ([SchubertSandwich/FlagVarieties/Foundations/Geometry/CompleteFlag.lean](../SchubertSandwich/FlagVarieties/Foundations/Geometry/CompleteFlag.lean))
- `Schubert.Geometry.CompleteFlag.permutationFlag` ([SchubertSandwich/FlagVarieties/Foundations/Geometry/CompleteFlag.lean](../SchubertSandwich/FlagVarieties/Foundations/Geometry/CompleteFlag.lean))
- `Schubert.Geometry.CompleteFlag.referenceFlag` ([SchubertSandwich/FlagVarieties/Foundations/Geometry/CompleteFlag.lean](../SchubertSandwich/FlagVarieties/Foundations/Geometry/CompleteFlag.lean))
- `SchubertIntersections.schubertIntersectionSet` ([SchubertSandwich/SchubertIntersections/IntersectionFibers.lean](../SchubertSandwich/SchubertIntersections/IntersectionFibers.lean))
- `FlagVarieties.FlagScheme.action_one` ([SchubertSandwich/FlagVarieties/Flag/Action.lean](../SchubertSandwich/FlagVarieties/Flag/Action.lean))
- `FlagVarieties.FlagScheme.action_mul` ([SchubertSandwich/FlagVarieties/Flag/Action.lean](../SchubertSandwich/FlagVarieties/Flag/Action.lean))
- `FlagVarieties.FlagScheme.locallyOfFiniteType_toSpec` ([SchubertSandwich/FlagVarieties/Flag/Basic.lean](../SchubertSandwich/FlagVarieties/Flag/Basic.lean))
- `FlagVarieties.FlagScheme.quasiCompact_toSpec` ([SchubertSandwich/FlagVarieties/Flag/Basic.lean](../SchubertSandwich/FlagVarieties/Flag/Basic.lean))
- `FlagVarieties.FlagScheme.universalFamily` ([SchubertSandwich/FlagVarieties/Flag/Basic.lean](../SchubertSandwich/FlagVarieties/Flag/Basic.lean))
- `FlagVarieties.FlagScheme.existsUnique_classify` ([SchubertSandwich/FlagVarieties/Flag/Basic.lean](../SchubertSandwich/FlagVarieties/Flag/Basic.lean))
- `FlagVarieties.FlagScheme.comp_classify` ([SchubertSandwich/FlagVarieties/Flag/Basic.lean](../SchubertSandwich/FlagVarieties/Flag/Basic.lean))
- `FlagVarieties.orbitMap_point_eq_of_mul` ([SchubertSandwich/FlagVarieties/Flag/Stabilizer.lean](../SchubertSandwich/FlagVarieties/Flag/Stabilizer.lean))
- `FlagVarieties.Foundations.FieldFlags.transport_step` ([SchubertSandwich/FlagVarieties/Foundations/Flags/Field.lean](../SchubertSandwich/FlagVarieties/Foundations/Flags/Field.lean))
- `FlagVarieties.Foundations.FieldFlags.transport_symm` ([SchubertSandwich/FlagVarieties/Foundations/Flags/Field.lean](../SchubertSandwich/FlagVarieties/Foundations/Flags/Field.lean))
- `FlagVarieties.Foundations.RingFlag.ofMatrix_step` ([SchubertSandwich/FlagVarieties/Foundations/Flags/RingMatrixFlag.lean](../SchubertSandwich/FlagVarieties/Foundations/Flags/RingMatrixFlag.lean))
- `FlagVarieties.Foundations.RingFlag.coordinateRingFlagBaseChange_ofMatrix` ([SchubertSandwich/FlagVarieties/Foundations/Flags/RingMatrixFlag.lean](../SchubertSandwich/FlagVarieties/Foundations/Flags/RingMatrixFlag.lean))
- `FlagVarieties.Foundations.RingFlag.toFieldFlag_transport` ([SchubertSandwich/FlagVarieties/Foundations/Flags/RingTransport.lean](../SchubertSandwich/FlagVarieties/Foundations/Flags/RingTransport.lean))
- `Schubert.Geometry.CompleteFlag.step_le_step` ([SchubertSandwich/FlagVarieties/Foundations/Geometry/CompleteFlag.lean](../SchubertSandwich/FlagVarieties/Foundations/Geometry/CompleteFlag.lean))
- `Schubert.Geometry.CompleteFlag.referenceFlag_step` ([SchubertSandwich/FlagVarieties/Foundations/Geometry/CompleteFlag.lean](../SchubertSandwich/FlagVarieties/Foundations/Geometry/CompleteFlag.lean))
- `Schubert.Geometry.CompleteFlag.permutationFlag_step` ([SchubertSandwich/FlagVarieties/Foundations/Geometry/CompleteFlag.lean](../SchubertSandwich/FlagVarieties/Foundations/Geometry/CompleteFlag.lean))
- `FlagVarieties.Foundations.QuotientCharts.globalQuotientFlagUniversalIso_unique` ([SchubertSandwich/FlagVarieties/Foundations/Schemes/GlobalQuotientFlagNaturality.lean](../SchubertSandwich/FlagVarieties/Foundations/Schemes/GlobalQuotientFlagNaturality.lean))
- `FlagVarieties.Foundations.QuotientCharts.globalQuotientFlagMorphism_targetIso` ([SchubertSandwich/FlagVarieties/Foundations/Schemes/GlobalQuotientFlagNaturality.lean](../SchubertSandwich/FlagVarieties/Foundations/Schemes/GlobalQuotientFlagNaturality.lean))
- `FlagVarieties.Foundations.QuotientCharts.QuotientFlagFamily.adjacent_kernel_vanish` ([SchubertSandwich/FlagVarieties/Foundations/Schemes/QuotientFlagFamily.lean](../SchubertSandwich/FlagVarieties/Foundations/Schemes/QuotientFlagFamily.lean))
- `FlagVarieties.Foundations.QuotientCharts.QuotientFlagFamily.matrixTransport_quotient` ([SchubertSandwich/FlagVarieties/Foundations/Schemes/QuotientFlagMatrixTransport.lean](../SchubertSandwich/FlagVarieties/Foundations/Schemes/QuotientFlagMatrixTransport.lean))
- `FlagVarieties.Foundations.QuotientCharts.SelectedFlag.chartPointMap_eq_iff_ringFlag_eq` ([SchubertSandwich/FlagVarieties/Foundations/Schemes/SelectedFlagChartPointFaithfulness.lean](../SchubertSandwich/FlagVarieties/Foundations/Schemes/SelectedFlagChartPointFaithfulness.lean))
- `FlagVarieties.Foundations.QuotientCharts.SelectedFlag.matrixAction_pullback_transport` ([SchubertSandwich/FlagVarieties/Foundations/Schemes/SelectedFlagMatrixActionNaturality.lean](../SchubertSandwich/FlagVarieties/Foundations/Schemes/SelectedFlagMatrixActionNaturality.lean))
- `FlagVarieties.Foundations.QuotientCharts.SelectedFlag.universalQuotient_initial_isIso` ([SchubertSandwich/FlagVarieties/Foundations/Schemes/SelectedFlagUniversalFamily.lean](../SchubertSandwich/FlagVarieties/Foundations/Schemes/SelectedFlagUniversalFamily.lean))
- `FlagVarieties.Foundations.QuotientCharts.selectedFlagUniversalTarget_last_isZero` ([SchubertSandwich/FlagVarieties/Foundations/Schemes/SelectedFlagUniversalFamily.lean](../SchubertSandwich/FlagVarieties/Foundations/Schemes/SelectedFlagUniversalFamily.lean))
- `FlagVarieties.FlagScheme.orbitMap_eq_orbitMapAt` ([SchubertSandwich/FlagVarieties/Schubert/Basic.lean](../SchubertSandwich/FlagVarieties/Schubert/Basic.lean))
- `FlagVarieties.standardRingFlag_eq_matrixFlag` ([SchubertSandwich/FlagVarieties/Schubert/Preimage.lean](../SchubertSandwich/FlagVarieties/Schubert/Preimage.lean))
- `Schubert.FinPermutation.length_trans_le` ([SchubertSandwich/FlagVarieties/TypeA/Permutations/AdjacentLength.lean](../SchubertSandwich/FlagVarieties/TypeA/Permutations/AdjacentLength.lean))
- `Schubert.FinPermutation.eq_refl_of_length_eq_zero` ([SchubertSandwich/FlagVarieties/TypeA/Permutations/AdjacentWordLength.lean](../SchubertSandwich/FlagVarieties/TypeA/Permutations/AdjacentWordLength.lean))
- `SchubertIntersections.schubertIntersectionCard.eq_between_opens` ([SchubertSandwich/SchubertIntersections/PrincipalGoodParameters.lean](../SchubertSandwich/SchubertIntersections/PrincipalGoodParameters.lean))
- `SchubertIntersections.schubertCoefficient_rank_one` ([SchubertSandwich/SchubertIntersections/SmallRanks.lean](../SchubertSandwich/SchubertIntersections/SmallRanks.lean))
- `SchubertIntersections.schubertCoefficient_rank_zero` ([SchubertSandwich/SchubertIntersections/SmallRanks.lean](../SchubertSandwich/SchubertIntersections/SmallRanks.lean))

### Monk inputs and single-cycle Pieri inputs (Section 1.1)

Status: **formalized**

- `Sandwich.schubertInputs_spec` ([SchubertSandwich/Paper/SchubertInputTypes.lean](../SchubertSandwich/Paper/SchubertInputTypes.lean))
- `Sandwich.IsSingleCyclePieri` ([SchubertSandwich/Paper/PieriInput.lean](../SchubertSandwich/Paper/PieriInput.lean))
- `Sandwich.SingleCyclePieriCode` ([SchubertSandwich/Paper/PieriInput.lean](../SchubertSandwich/Paper/PieriInput.lean))
- `Sandwich.singleCyclePieriInput_iff` ([SchubertSandwich/Paper/PieriInput.lean](../SchubertSandwich/Paper/PieriInput.lean))
- `Sandwich.schubertDefinition_spec` ([SchubertSandwich/Paper/RestrictedSchubert.lean](../SchubertSandwich/Paper/RestrictedSchubert.lean))
- `Sandwich.schubert` ([SchubertSandwich/Paper/SchubertInput.lean](../SchubertSandwich/Paper/SchubertInput.lean))
- `Sandwich.schubertNonadj` ([SchubertSandwich/Paper/RestrictedSchubert.lean](../SchubertSandwich/Paper/RestrictedSchubert.lean))
- `Sandwich.NonadjacentSchubertCode` ([SchubertSandwich/Paper/RestrictedSchubert.lean](../SchubertSandwich/Paper/RestrictedSchubert.lean))
- `Sandwich.IsNonadjacentSimpleProduct` ([SchubertSandwich/Paper/RestrictedSchubert.lean](../SchubertSandwich/Paper/RestrictedSchubert.lean))

### The class $\\#\mathrm{P}$ (Section 1.1)

Status: **formalized**

Here the verifier reads the input and the witness as one bitstring under a fixed pairing of bitstrings, and a shorter witness format is one of length $\ell(x)$ with $1^{\ell(x)}$ computable in polynomial time.

- `RelativizedClasses.sharpP_spec` ([SchubertSandwich/RelativizedClasses/ClassSpecs.lean](../SchubertSandwich/RelativizedClasses/ClassSpecs.lean))
- `RelativizedClasses.SharpP` ([SchubertSandwich/RelativizedClasses/Counting.lean](../SchubertSandwich/RelativizedClasses/Counting.lean))
- `RelativizedClasses.witnessCount_zeroPadding` ([SchubertSandwich/RelativizedClasses/Padding.lean](../SchubertSandwich/RelativizedClasses/Padding.lean))

### The class $\mathrm{GapP}$ (Section 1.1)

Status: **formalized**

- `RelativizedClasses.gapP_spec` ([SchubertSandwich/RelativizedClasses/GapPSpec.lean](../SchubertSandwich/RelativizedClasses/GapPSpec.lean))
- `RelativizedClasses.GapP` ([SchubertSandwich/RelativizedClasses/Parity.lean](../SchubertSandwich/RelativizedClasses/Parity.lean))

### Panova's unary Littlewood–Richardson theorem (Section 1.2)

Status: **not formalized**

Not formalized: the paper cites this result of another work as background, and no proof uses it.


### Metric reductions (Section 1.2)

Status: **formalized**

- `RelativizedClasses.metricReductions_spec` ([SchubertSandwich/RelativizedClasses/MetricComposition.lean](../SchubertSandwich/RelativizedClasses/MetricComposition.lean))
- `RelativizedClasses.MetricReduction` ([SchubertSandwich/RelativizedClasses/Metric.lean](../SchubertSandwich/RelativizedClasses/Metric.lean))
- `RelativizedClasses.MetricReduces` ([SchubertSandwich/RelativizedClasses/Metric.lean](../SchubertSandwich/RelativizedClasses/Metric.lean))
- `RelativizedClasses.MetricSharpPHard` ([SchubertSandwich/RelativizedClasses/Metric.lean](../SchubertSandwich/RelativizedClasses/Metric.lean))
- `RelativizedClasses.MetricSharpPComplete` ([SchubertSandwich/RelativizedClasses/Metric.lean](../SchubertSandwich/RelativizedClasses/Metric.lean))
- `RelativizedClasses.MetricReduces.trans` ([SchubertSandwich/RelativizedClasses/MetricComposition.lean](../SchubertSandwich/RelativizedClasses/MetricComposition.lean))

### $3$-CNF formulas and $\\#\mathrm{SAT}$ (Section 1.2)

Status: **formalized**

- `Permanents.threeCNFDefinitions_spec` ([SchubertSandwich/Permanents/ThreeCNFSpec.lean](../SchubertSandwich/Permanents/ThreeCNFSpec.lean))
- `Permanents.countCNF` ([SchubertSandwich/Permanents/CountingCookLevinPadding.lean](../SchubertSandwich/Permanents/CountingCookLevinPadding.lean))
- `Permanents.CNFThree` ([SchubertSandwich/Permanents/MatrixCNFNormalize.lean](../SchubertSandwich/Permanents/MatrixCNFNormalize.lean))
- `Permanents.CNFInWidth` ([SchubertSandwich/Permanents/MatrixCNFGates.lean](../SchubertSandwich/Permanents/MatrixCNFGates.lean))
- `Permanents.sharpP_parsimonious_threeCNF` ([SchubertSandwich/Permanents/SharpPThreeCNF.lean](../SchubertSandwich/Permanents/SharpPThreeCNF.lean))
- `Permanents.threeCNFCount_parsimoniousComplete` ([SchubertSandwich/Permanents/OddThreeCNF.lean](../SchubertSandwich/Permanents/OddThreeCNF.lean))
- `Permanents.threeCNFCount_mem_SharpP` ([SchubertSandwich/Permanents/OddThreeCNF.lean](../SchubertSandwich/Permanents/OddThreeCNF.lean))

### Theorem 1.1 (`thm:low-bits`)

Status: **formalized**

Here a $3$-CNF formula on $N$ variables is given together with $1^N$, so that all $2^N$ assignments are counted, and $\\#\mathrm{SAT}$ is $0$ on strings that do not encode such a formula.

- `Sandwich.lowBitsTheorem_spec` ([SchubertSandwich/Paper/SATCountingMetric.lean](../SchubertSandwich/Paper/SATCountingMetric.lean))
- `Sandwich.satPieriQuery_spec` ([SchubertSandwich/Paper/SATPieriQuery.lean](../SchubertSandwich/Paper/SATPieriQuery.lean))
- `Sandwich.satPieriQuery_mem_FP` ([SchubertSandwich/Paper/SATPieriProgram.lean](../SchubertSandwich/Paper/SATPieriProgram.lean))
- `Sandwich.satCountingMetricReduction_restricted` ([SchubertSandwich/Paper/SATCountingMetric.lean](../SchubertSandwich/Paper/SATCountingMetric.lean))
- `Sandwich.pieriSequence_card_eq_allocations` ([SchubertSandwich/Paper/PieriAllocationEquiv.lean](../SchubertSandwich/Paper/PieriAllocationEquiv.lean))

### Parsimonious reductions and $\mathrm{RP}$ (Section 1.2)

Status: **not formalized**

Not formalized: the argument rests on Pak and Robichaux's theorem that $\mathrm{SchubertVanishing}$ lies in $\mathrm{coRP}$, which is not proved here.


### The class $\oplus\mathrm{P}$ and SchubertOdd (Section 1.2)

Status: **formalized**

- `Sandwich.parityAndSchubertOdd_spec` ([SchubertSandwich/Paper/SATParityReduction.lean](../SchubertSandwich/Paper/SATParityReduction.lean))
- `RelativizedClasses.ParityP` ([SchubertSandwich/RelativizedClasses/Parity.lean](../SchubertSandwich/RelativizedClasses/Parity.lean))
- `RelativizedClasses.ManyOneReduction` ([SchubertSandwich/RelativizedClasses/Parity.lean](../SchubertSandwich/RelativizedClasses/Parity.lean))
- `Sandwich.satOddToSchubert` ([SchubertSandwich/Paper/SATParityReduction.lean](../SchubertSandwich/Paper/SATParityReduction.lean))
- `Permanents.oddThreeCNF_parityHard` ([SchubertSandwich/Permanents/OddThreeCNF.lean](../SchubertSandwich/Permanents/OddThreeCNF.lean))
- `Permanents.oddThreeCNF_parityComplete` ([SchubertSandwich/Permanents/OddThreeCNF.lean](../SchubertSandwich/Permanents/OddThreeCNF.lean))
- `Permanents.oddThreeCNF_mem_ParityP` ([SchubertSandwich/Permanents/OddThreeCNF.lean](../SchubertSandwich/Permanents/OddThreeCNF.lean))

### Corollary 1.2 (`cor:schubert-odd`)

Status: **formalized**

The restriction to single-cycle Pieri inputs is the language of strings that encode a single-cycle Pieri input with odd coefficient.

- `Sandwich.schubertOddComplete_spec` ([SchubertSandwich/Paper/SATParityReduction.lean](../SchubertSandwich/Paper/SATParityReduction.lean))
- `Permanents.oddThreeCNF_parityHard` ([SchubertSandwich/Permanents/OddThreeCNF.lean](../SchubertSandwich/Permanents/OddThreeCNF.lean))
- `Sandwich.schubertOddPieri_mem_ParityP` ([SchubertSandwich/Paper/SchubertOddPieri.lean](../SchubertSandwich/Paper/SchubertOddPieri.lean))

### SchubertOdd is in $\oplus\mathrm{P}$ (Section 1.2)

Status: **formalized**

Cited in the paper and proved here: $c^w\_{u,v}$ is the constant term of $\partial\_w(\mathfrak S\_u\mathfrak S\_v)$ with $\mathfrak S\_u=\partial\_{u^{-1}w\_0}x^\delta$, and expanding each divided difference of a monomial term by term writes it as a difference of two counts of polynomial-length paths.

- `Sandwich.schubertParityMembership_spec` ([SchubertSandwich/Paper/SchubertGapP.lean](../SchubertSandwich/Paper/SchubertGapP.lean))
- `Sandwich.schubert_mem_GapP` ([SchubertSandwich/Paper/SchubertGapP.lean](../SchubertSandwich/Paper/SchubertGapP.lean))
- `Sandwich.schubertOdd_mem_ParityP` ([SchubertSandwich/Paper/SchubertGapP.lean](../SchubertSandwich/Paper/SchubertGapP.lean))
- `Sandwich.singleCyclePieriCode_mem_P` ([SchubertSandwich/Paper/PieriInputRecognition.lean](../SchubertSandwich/Paper/PieriInputRecognition.lean))

### No parsimonious reduction to the permanent (Section 1.2)

Status: **formalized**

- `Sandwich.noParsimoniousPermanent_spec` ([SchubertSandwich/Paper/SATParityReduction.lean](../SchubertSandwich/Paper/SATParityReduction.lean))
- `Permanents.permanent_modEq_det` ([SchubertSandwich/Permanents/PermanentParity.lean](../SchubertSandwich/Permanents/PermanentParity.lean))
- `Permanents.integerPermanentOdd_mem_P` ([SchubertSandwich/Permanents/PermanentParityFP.lean](../SchubertSandwich/Permanents/PermanentParityFP.lean))

### Theorem 1.3 (`thm:hardness`)

Status: **formalized**

Here the zero-one permanent takes $1^k0$ followed by the entries of a $k\times k$ zero-one matrix in row-major order, with value $0$ on other strings and $1$ for $k=0$. Schubert on the restriction is the function equal to Schubert on valid triples whose $v$ is such a product and to $0$ on all other strings.

- `Sandwich.exactCountingHardness` ([SchubertSandwich/Paper/ExactCountingHardness.lean](../SchubertSandwich/Paper/ExactCountingHardness.lean))
- `Permanents.permanentAllocationMetricReduction` ([SchubertSandwich/Permanents/AllocationIntervalReduction.lean](../SchubertSandwich/Permanents/AllocationIntervalReduction.lean))
- `Permanents.permanentAllocationMetric_queryIn` ([SchubertSandwich/Permanents/AllocationIntervalReduction.lean](../SchubertSandwich/Permanents/AllocationIntervalReduction.lean))
- `Permanents.perm01_metric_hard` ([SchubertSandwich/Permanents/ValiantHardness.lean](../SchubertSandwich/Permanents/ValiantHardness.lean))

### Turing hardness through interval permanents (Section 1.2)

Status: **formalized**

Here a polynomial-time Turing reduction computes each of polynomially many queries in polynomial time from the input and the binary answers so far. Turing hardness is derived from the metric reductions of Theorem 1.3, without Liu and Meng's theorem.

- `Sandwich.intervalTuringHardness_spec` ([SchubertSandwich/Paper/ExactCountingHardness.lean](../SchubertSandwich/Paper/ExactCountingHardness.lean))
- `Permanents.intervalPerm01_mem_SharpP` ([SchubertSandwich/Permanents/SATAllocationCounting.lean](../SchubertSandwich/Permanents/SATAllocationCounting.lean))
- `Permanents.permanentAllocationMetricReduction` ([SchubertSandwich/Permanents/AllocationIntervalReduction.lean](../SchubertSandwich/Permanents/AllocationIntervalReduction.lean))
- `RelativizedClasses.TuringReduction` ([SchubertSandwich/RelativizedClasses/Turing.lean](../SchubertSandwich/RelativizedClasses/Turing.lean))
- `RelativizedClasses.TuringSharpPHard` ([SchubertSandwich/RelativizedClasses/Turing.lean](../SchubertSandwich/RelativizedClasses/Turing.lean))
- `RelativizedClasses.MetricReduces.toTuring` ([SchubertSandwich/RelativizedClasses/MetricTuring.lean](../SchubertSandwich/RelativizedClasses/MetricTuring.lean))
- `RelativizedClasses.sharpP_polynomialCountOutput` ([SchubertSandwich/RelativizedClasses/ShortOutputs.lean](../SchubertSandwich/RelativizedClasses/ShortOutputs.lean))

### The class $\mathrm{BP}\cdot\\#\mathrm{P}$ (Section 1.3)

Status: **formalized**

- `RelativizedClasses.bpSharpP_spec` ([SchubertSandwich/RelativizedClasses/ClassSpecs.lean](../SchubertSandwich/RelativizedClasses/ClassSpecs.lean))
- `RelativizedClasses.BPSharpP` ([SchubertSandwich/RelativizedClasses/Randomized.lean](../SchubertSandwich/RelativizedClasses/Randomized.lean))

### Theorem 1.4 (a common-witness $\mathrm{BP}\cdot\\#\mathrm{P}$ sandwich) (`thm:sandwich`)

Status: **formalized**

Stated for every bitstring $\mathbf w$, with $x$ the pair of $\mathbf w$ and $1^s$, and the predicates applied to $x$, $R$ and $W$ combined by the same fixed pairing of bitstrings. The lengths are FP-computable in the sense that $1^{\ell\_{\mathrm{seed}}(x)}$ and $1^{\ell\_{\mathrm{wit}}(x)}$ are computed in polynomial time.

- `Sandwich.sandwich` ([SchubertSandwich/Paper/Sandwich.lean](../SchubertSandwich/Paper/Sandwich.lean))
- `Sandwich.raw_sandwich_pointwise` ([SchubertSandwich/Paper/RawPointwise.lean](../SchubertSandwich/Paper/RawPointwise.lean))
- `Sandwich.raw_gap_average_le` ([SchubertSandwich/Paper/DiscrepancyCounts.lean](../SchubertSandwich/Paper/DiscrepancyCounts.lean))
- `CubeCovers.gap_average_le_of_decoder` ([SchubertSandwich/CubeCovers/DecoderCount.lean](../SchubertSandwich/CubeCovers/DecoderCount.lean))
- `Sandwich.raw_sandwich_counts` ([SchubertSandwich/Paper/RawSandwich.lean](../SchubertSandwich/Paper/RawSandwich.lean))
- `Sandwich.rawLower_mem_FP` ([SchubertSandwich/Paper/RawPredicateFP.lean](../SchubertSandwich/Paper/RawPredicateFP.lean))
- `Sandwich.rawUpper_mem_FP` ([SchubertSandwich/Paper/RawPredicateFP.lean](../SchubertSandwich/Paper/RawPredicateFP.lean))
- `Sandwich.joint_seed_success` ([SchubertSandwich/Paper/RawSandwich.lean](../SchubertSandwich/Paper/RawSandwich.lean))
- `CubeCovers.acceptedBits` ([SchubertSandwich/CubeCovers/BitCounts.lean](../SchubertSandwich/CubeCovers/BitCounts.lean))
- `CubeCovers.card_acceptedBits_all_false` ([SchubertSandwich/CubeCovers/BitCounts.lean](../SchubertSandwich/CubeCovers/BitCounts.lean))
- `CubeCovers.card_acceptedBits_gap` ([SchubertSandwich/CubeCovers/BitCounts.lean](../SchubertSandwich/CubeCovers/BitCounts.lean))
- `Sandwich.bpCounting_spec` ([SchubertSandwich/Paper/CountingConsequences.lean](../SchubertSandwich/Paper/CountingConsequences.lean))
- `Sandwich.rawGap_mem_FP` ([SchubertSandwich/Paper/CountingConsequences.lean](../SchubertSandwich/Paper/CountingConsequences.lean))
- `Sandwich.gapCount_eq_card_sdiff` ([SchubertSandwich/Paper/CountingVerifier.lean](../SchubertSandwich/Paper/CountingVerifier.lean))
- `RelativizedClasses.mem_BPSharpP_of_seedCounts` ([SchubertSandwich/RelativizedClasses/SeedPadding.lean](../SchubertSandwich/RelativizedClasses/SeedPadding.lean))

### Theorem 1.7 (exact counting with one $\mathrm{NP}$ query) (`cor:oracle-counting`)

Status: **formalized**

Here $\\#\mathrm P^{\mathrm{NP}}$ with one query per branch means witness counting for a verifier that computes one query string from its input and witness in polynomial time and then decides in polynomial time from them and the answer of an oracle in $\mathrm{NP}$.

- `Sandwich.oracleCounting_spec` ([SchubertSandwich/Paper/OracleCounting.lean](../SchubertSandwich/Paper/OracleCounting.lean))
- `Sandwich.schubert_mem_SharpPRelOneQuery` ([SchubertSandwich/Paper/OracleCounting.lean](../SchubertSandwich/Paper/OracleCounting.lean))
- `Sandwich.schubert_mem_SharpP_of_P_eq_NP` ([SchubertSandwich/Paper/OracleCounting.lean](../SchubertSandwich/Paper/OracleCounting.lean))
- `Sandwich.oneQueryRecordLength` ([SchubertSandwich/Paper/OneQueryRequest.lean](../SchubertSandwich/Paper/OneQueryRequest.lean))
- `Sandwich.oneQueryRequest_mem_FP` ([SchubertSandwich/Paper/OneQueryRequest.lean](../SchubertSandwich/Paper/OneQueryRequest.lean))
- `RelativizedClasses.PRelOneQuery` ([SchubertSandwich/RelativizedClasses/OneQuery.lean](../SchubertSandwich/RelativizedClasses/OneQuery.lean))
- `RelativizedClasses.SharpPRelOneQuery` ([SchubertSandwich/RelativizedClasses/OneQuery.lean](../SchubertSandwich/RelativizedClasses/OneQuery.lean))
- `RelativizedClasses.SharpPRelOneQuery_subset_SharpPRel` ([SchubertSandwich/RelativizedClasses/OneQuery.lean](../SchubertSandwich/RelativizedClasses/OneQuery.lean))
- `RelativizedClasses.SharpPRel_eq_SharpP` ([SchubertSandwich/RelativizedClasses/TranscriptSimulation.lean](../SchubertSandwich/RelativizedClasses/TranscriptSimulation.lean))
- `RelativizedClasses.mem_SharpPRel_of_unary_length` ([SchubertSandwich/RelativizedClasses/Preprocessing.lean](../SchubertSandwich/RelativizedClasses/Preprocessing.lean))
- `RelativizedClasses.oracle_mem_PRel` ([SchubertSandwich/RelativizedClasses/Basic.lean](../SchubertSandwich/RelativizedClasses/Basic.lean))
- `RelativizedClasses.PRel` ([SchubertSandwich/RelativizedClasses/Oracles.lean](../SchubertSandwich/RelativizedClasses/Oracles.lean))
- `RelativizedClasses.FPRel_eq_FP` ([SchubertSandwich/RelativizedClasses/TranscriptSimulation.lean](../SchubertSandwich/RelativizedClasses/TranscriptSimulation.lean))
- `RelativizedClasses.FPRel` ([SchubertSandwich/RelativizedClasses/Oracles.lean](../SchubertSandwich/RelativizedClasses/Oracles.lean))
- `RelativizedClasses.transcript_zero` ([SchubertSandwich/RelativizedClasses/Oracles.lean](../SchubertSandwich/RelativizedClasses/Oracles.lean))
- `RelativizedClasses.transcript` ([SchubertSandwich/RelativizedClasses/Oracles.lean](../SchubertSandwich/RelativizedClasses/Oracles.lean))
- `RelativizedClasses.mem_P_iff_fpPred` ([SchubertSandwich/RelativizedClasses/DecisionBridge.lean](../SchubertSandwich/RelativizedClasses/DecisionBridge.lean))
- `Complexity.FPPred` ([vendor/complexitylib/Complexitylib/Classes/P/Unary/Defs.lean](../vendor/complexitylib/Complexitylib/Classes/P/Unary/Defs.lean))
- `RelativizedClasses.certificateCounterIdx_val` ([SchubertSandwich/RelativizedClasses/CertificateSetup.lean](../SchubertSandwich/RelativizedClasses/CertificateSetup.lean))
- `RelativizedClasses.certificateCounterIdx` ([SchubertSandwich/RelativizedClasses/CertificateSetup.lean](../SchubertSandwich/RelativizedClasses/CertificateSetup.lean))
- `RelativizedClasses.union_mem_NP_of_polyExistsClass_P` ([SchubertSandwich/RelativizedClasses/CertificateUnion.lean](../SchubertSandwich/RelativizedClasses/CertificateUnion.lean))
- `RelativizedClasses.unionCertificateVerifier` ([SchubertSandwich/RelativizedClasses/CertificateUnion.lean](../SchubertSandwich/RelativizedClasses/CertificateUnion.lean))

### The problem SchubertThreshold (Section 1.3)

Status: **formalized**

Here $y$ is the pair of the Schubert input and the binary digits of $k$, least significant first, and every other string is a no-instance.

- `Sandwich.mem_schubertThreshold_code` ([SchubertSandwich/Paper/ThresholdInput.lean](../SchubertSandwich/Paper/ThresholdInput.lean))
- `Sandwich.schubertThreshold` ([SchubertSandwich/Paper/ThresholdInput.lean](../SchubertSandwich/Paper/ThresholdInput.lean))
- `Sandwich.ThresholdCodeValid` ([SchubertSandwich/Paper/ThresholdInput.lean](../SchubertSandwich/Paper/ThresholdInput.lean))
- `Sandwich.thresholdCode` ([SchubertSandwich/Paper/ThresholdInput.lean](../SchubertSandwich/Paper/ThresholdInput.lean))
- `Sandwich.thresholdTriple_code` ([SchubertSandwich/Paper/ThresholdInput.lean](../SchubertSandwich/Paper/ThresholdInput.lean))
- `Sandwich.thresholdValue_code` ([SchubertSandwich/Paper/ThresholdInput.lean](../SchubertSandwich/Paper/ThresholdInput.lean))
- `Sandwich.thresholdCode_valid` ([SchubertSandwich/Paper/ThresholdInput.lean](../SchubertSandwich/Paper/ThresholdInput.lean))

### Corollary 1.8 (`cor:threshold`)

Status: **formalized**

Stated for polynomials $f$ with nonnegative integer coefficients.

- `Sandwich.threshold_spec` ([SchubertSandwich/Paper/ThresholdNP.lean](../SchubertSandwich/Paper/ThresholdNP.lean))
- `Sandwich.boundedSchubertThreshold` ([SchubertSandwich/Paper/ThresholdInput.lean](../SchubertSandwich/Paper/ThresholdInput.lean))
- `Sandwich.thresholdVerifier_mem_P` ([SchubertSandwich/Paper/ThresholdVerifier.lean](../SchubertSandwich/Paper/ThresholdVerifier.lean))
- `Sandwich.thresholdVerifier_sound` ([SchubertSandwich/Paper/ThresholdSemantics.lean](../SchubertSandwich/Paper/ThresholdSemantics.lean))
- `Sandwich.thresholdCertificate_exists` ([SchubertSandwich/Paper/ThresholdNP.lean](../SchubertSandwich/Paper/ThresholdNP.lean))
- `CubeCovers.le_card_iff_exists_ordered_witnesses` ([SchubertSandwich/CubeCovers/OrderedWitnesses.lean](../SchubertSandwich/CubeCovers/OrderedWitnesses.lean))

### Zimand's hypothesis (Section 1.4)

Status: **formalized**

A Lean proposition and a hypothesis of Theorem 1.9 and Proposition 6.7, never an axiom. $\mathrm{PSPACE}\ne\mathrm{EXP}$ is proved from it as in the paper: every language in $\mathrm{PSPACE}$ has polynomial-size circuits with membership gates for the complete language.

- `RelativizedClasses.ZimandCircuit` ([SchubertSandwich/RelativizedClasses/ZimandHardness.lean](../SchubertSandwich/RelativizedClasses/ZimandHardness.lean))
- `RelativizedClasses.ZimandCircuitReal` ([SchubertSandwich/RelativizedClasses/ZimandExponents.lean](../SchubertSandwich/RelativizedClasses/ZimandExponents.lean))
- `RelativizedClasses.zimandHypotheses_spec` ([SchubertSandwich/RelativizedClasses/ZimandCircuitSeparation.lean](../SchubertSandwich/RelativizedClasses/ZimandCircuitSeparation.lean))
- `RelativizedClasses.pspace_ne_exp_of_zimandCircuit` ([SchubertSandwich/RelativizedClasses/ZimandCircuitSeparation.lean](../SchubertSandwich/RelativizedClasses/ZimandCircuitSeparation.lean))
- `RelativizedClasses.E_subset_EXP` ([SchubertSandwich/RelativizedClasses/ZimandSeparation.lean](../SchubertSandwich/RelativizedClasses/ZimandSeparation.lean))

### Applications of Zimand's hypothesis (Section 1.4)

Status: **not formalized**

Not formalized: the paper cites these results of other works as background, and no proof uses them.


### The hierarchy of hardness hypotheses (Section 1.4)

Status: **not formalized**

Not formalized: background, and no proof uses it. The consequence $\mathrm{PSPACE}\ne\mathrm{EXP}$ stated in the same paragraph is formalized with Zimand's hypothesis (Section 1.4).


### Korten and Santhanam's $\mathsf{SH}(\mathrm{NP},1)$ (Section 1.4)

Status: **formalized**

A Lean proposition and a hypothesis of Theorem 1.9 and Proposition A.1, never an axiom. It is stated for every admissible pair of time and output-length bounds, with $\epsilon$ written as a ratio $p/q$ of positive integers: advice of length $m$ with $m^q\le L^p$ and running time $t$ with $t^q\le T(L)^p$, for deterministic machines with a $\mathrm{SAT}$ oracle. The case the paper uses, every polynomial clock $(L+1)^K$ with $p$ and $q$ independent of $K$, is derived from it.

- `StrongHardness.StrongHardnessNP` ([SchubertSandwich/StrongHardness/HardnessHypothesis.lean](../SchubertSandwich/StrongHardness/HardnessHypothesis.lean))
- `StrongHardness.HardForSATPrinters` ([SchubertSandwich/StrongHardness/HardnessHypothesis.lean](../SchubertSandwich/StrongHardness/HardnessHypothesis.lean))
- `StrongHardness.HardnessBounds` ([SchubertSandwich/StrongHardness/HardnessHypothesis.lean](../SchubertSandwich/StrongHardness/HardnessHypothesis.lean))
- `StrongHardness.UnaryPrinter` ([SchubertSandwich/StrongHardness/HardnessHypothesis.lean](../SchubertSandwich/StrongHardness/HardnessHypothesis.lean))
- `StrongHardness.StrongHardnessNP.polynomialWords` ([SchubertSandwich/StrongHardness/PolynomialWords.lean](../SchubertSandwich/StrongHardness/PolynomialWords.lean))
- `StrongHardness.polynomialIdentity_hardnessBounds` ([SchubertSandwich/StrongHardness/PolynomialClocks.lean](../SchubertSandwich/StrongHardness/PolynomialClocks.lean))

### Theorem 1.9 (`thm:conditional-zimand`)

Status: **formalized**

Stated under the disjunction of Zimand's circuit hardness hypothesis and $\mathsf{SH}(\mathrm{NP},1)$, two Lean propositions, neither an axiom. In the parsimonious reduction, $\\#\mathrm{SAT}$ is evaluated on CNF formulas given together with $1^N$ for their number $N$ of variables and is $0$ on strings that do not encode such a formula.

- `Sandwich.conditionalSchubert` ([SchubertSandwich/Paper/ConditionalCountingTheorem.lean](../SchubertSandwich/Paper/ConditionalCountingTheorem.lean))
- `Sandwich.ConditionalSchubert` ([SchubertSandwich/Paper/ConditionalCountingTheorem.lean](../SchubertSandwich/Paper/ConditionalCountingTheorem.lean))
- `Sandwich.ZimandSchubertConclusion` ([SchubertSandwich/Paper/ConditionalTargetSelection.lean](../SchubertSandwich/Paper/ConditionalTargetSelection.lean))
- `Sandwich.zimandSchubertConclusion_of_mem` ([SchubertSandwich/Paper/ConditionalTargetSelection.lean](../SchubertSandwich/Paper/ConditionalTargetSelection.lean))
- `Sandwich.zimandSchubertConclusion_of_targets` ([SchubertSandwich/Paper/ConditionalCountConclusion.lean](../SchubertSandwich/Paper/ConditionalCountConclusion.lean))
- `Sandwich.zimandSchubert` ([SchubertSandwich/Paper/ConditionalCountingTheorem.lean](../SchubertSandwich/Paper/ConditionalCountingTheorem.lean))
- `Sandwich.ZimandSchubert` ([SchubertSandwich/Paper/ConditionalTargetSelection.lean](../SchubertSandwich/Paper/ConditionalTargetSelection.lean))

### Interval allocations (Section 2)

Status: **formalized**

- `Permanents.intervalAllocations_spec` ([SchubertSandwich/Permanents/AllocationMatrix.lean](../SchubertSandwich/Permanents/AllocationMatrix.lean))

### Exactly-one constraints (Section 2.1)

Status: **formalized**

- `Permanents.exactlyOneConstraints_spec` ([SchubertSandwich/Permanents/ExactlyOneCNFCode.lean](../SchubertSandwich/Permanents/ExactlyOneCNFCode.lean))

### Construction 2.1 (`con:constraint-multigraph`)

Status: **formalized**

- `Permanents.constraintMultigraph_spec` ([SchubertSandwich/Permanents/OrientationModelSpec.lean](../SchubertSandwich/Permanents/OrientationModelSpec.lean))

### Example 2.2 (`ex:constraint-multigraph`)

Status: **formalized**

- `Permanents.constraintMultigraphExample_spec` ([SchubertSandwich/Permanents/ConstraintMultigraphExampleSpec.lean](../SchubertSandwich/Permanents/ConstraintMultigraphExampleSpec.lean))
- `Permanents.constraintMultigraphExample_formula` ([SchubertSandwich/Permanents/ConstraintMultigraphExampleSpec.lean](../SchubertSandwich/Permanents/ConstraintMultigraphExampleSpec.lean))
- `Permanents.constraintMultigraphExample_system` ([SchubertSandwich/Permanents/ConstraintMultigraphExampleSpec.lean](../SchubertSandwich/Permanents/ConstraintMultigraphExampleSpec.lean))
- `Permanents.constraintMultigraphExample_lastZ` ([SchubertSandwich/Permanents/ConstraintMultigraphExampleData.lean](../SchubertSandwich/Permanents/ConstraintMultigraphExampleData.lean))
- `Permanents.constraintMultigraph_example` ([SchubertSandwich/Permanents/ConstraintMultigraphExample.lean](../SchubertSandwich/Permanents/ConstraintMultigraphExample.lean))

### Lemma 2.3 (`lem:sat-orientations`)

Status: **formalized**

- `Permanents.satOrientation_spec` ([SchubertSandwich/Permanents/OrientationSpec.lean](../SchubertSandwich/Permanents/OrientationSpec.lean))
- `Permanents.satOrientationCode_mem_FP` ([SchubertSandwich/Permanents/OrientationCode.lean](../SchubertSandwich/Permanents/OrientationCode.lean))
- `Permanents.exactlyOneClauseSystem_spec` ([SchubertSandwich/Permanents/ExactlyOneCNFCode.lean](../SchubertSandwich/Permanents/ExactlyOneCNFCode.lean))
- `Permanents.cnfOrientationCount_modEq` ([SchubertSandwich/Permanents/ExactlyOneOrientationCount.lean](../SchubertSandwich/Permanents/ExactlyOneOrientationCount.lean))
- `Permanents.satOrientationModel_spec` ([SchubertSandwich/Permanents/OrientationModelSpec.lean](../SchubertSandwich/Permanents/OrientationModelSpec.lean))
- `Permanents.subdivisionRecord_readback` ([SchubertSandwich/Permanents/OrientationTypedRecord.lean](../SchubertSandwich/Permanents/OrientationTypedRecord.lean))

### Lemma 2.4 (`lem:sat-allocations`)

Status: **formalized**

- `Permanents.bipartiteIntervalReduction_spec` ([SchubertSandwich/Permanents/BipartiteIntervalReduction.lean](../SchubertSandwich/Permanents/BipartiteIntervalReduction.lean))
- `Permanents.allocationProduct_coefficient` ([SchubertSandwich/Permanents/OrientationIntervalExpansion.lean](../SchubertSandwich/Permanents/OrientationIntervalExpansion.lean))
- `Permanents.orientationPolynomial_count` ([SchubertSandwich/Permanents/OrientationIntervalExpansion.lean](../SchubertSandwich/Permanents/OrientationIntervalExpansion.lean))

### Equation (2.5) (`eq:allocation-product`)

Status: **formalized**

- `Permanents.allocationProduct_coefficient` ([SchubertSandwich/Permanents/OrientationIntervalExpansion.lean](../SchubertSandwich/Permanents/OrientationIntervalExpansion.lean))

### Equation (2.6) (`eq:orientation-product`)

Status: **formalized**

- `Permanents.orientationPolynomial_count` ([SchubertSandwich/Permanents/OrientationIntervalExpansion.lean](../SchubertSandwich/Permanents/OrientationIntervalExpansion.lean))

### The interval endpoint word (Section 2.2)

Status: **formalized**

- `Sandwich.intervalEndpointWord_spec` ([SchubertSandwich/Paper/IntervalEndpointWord.lean](../SchubertSandwich/Paper/IntervalEndpointWord.lean))

### Equation (2.7) (`eq:site-layout`)

Status: **formalized**

- `Sandwich.intervalEndpointWord_siteLayout` ([SchubertSandwich/Paper/IntervalEndpointWord.lean](../SchubertSandwich/Paper/IntervalEndpointWord.lean))

### Equation (2.8) (`eq:cut-spacing`)

Status: **formalized**

- `Sandwich.intervalEndpointWord_consecutiveCuts` ([SchubertSandwich/Paper/IntervalEndpointWord.lean](../SchubertSandwich/Paper/IntervalEndpointWord.lean))

### Example 2.9 (`ex:interval-endpoint-word`)

Status: **formalized**

- `Sandwich.intervalEndpointWord_example` ([SchubertSandwich/Paper/IntervalEndpointWord.lean](../SchubertSandwich/Paper/IntervalEndpointWord.lean))

### Lemma 2.10 (`lem:spaced-cuts`)

Status: **formalized**

Here $\sigma\_w$ is the image of $\mathfrak S\_w$ in the coinvariant algebra $\mathbb Z\[x\_1,\ldots,x\_n\]/(e\_1,\ldots,e\_n)$, which Borel's presentation identifies with $H^\*(\mathrm{Fl}(n),\mathbb Z)$.

- `SchubertPolynomial.spacedCutProduct` ([SchubertSandwich/SchubertPolynomials/Products/SpacedCuts.lean](../SchubertSandwich/SchubertPolynomials/Products/SpacedCuts.lean))

### Macdonald's block-sum formula (Section 2.2)

Status: **formalized**

Cited in the paper and proved here for two factors, $u$ moving only positions up to $m$ and $v$ fixing them, by induction on $\ell(u)+\ell(v)$ through divided differences and constant terms; the general case follows by iteration.

- `SchubertPolynomial.schubert_mul_of_disjoint_intervals` ([SchubertSandwich/SchubertPolynomials/Products/BlockSum.lean](../SchubertSandwich/SchubertPolynomials/Products/BlockSum.lean))

### The Bruhat cover criterion (Section 2.2)

Status: **formalized**

- `Schubert.FinPermutation.upwardSwap_iff_gap` ([SchubertSandwich/Permutations/Statistics/TwoCoverWeightsBase.lean](../SchubertSandwich/Permutations/Statistics/TwoCoverWeightsBase.lean))

### Equation (2.11) (`eq:two-box-column-pieri`)

Status: **formalized**

Cited in the paper from Sottile and proved here for Schubert polynomials, by expanding the product with $e\_2(x\_1,\ldots,x\_k)$, which represents $\sigma\_{s\_{k-1}s\_k}$, through two applications of Monk's rule.

- `Sandwich.schubertCoefficient_columnPieri` ([SchubertSandwich/Paper/PieriCoefficient.lean](../SchubertSandwich/Paper/PieriCoefficient.lean))
- `SchubertPolynomial.structureConst_column` ([SchubertSandwich/SchubertPolynomials/Products/Pieri.lean](../SchubertSandwich/SchubertPolynomials/Products/Pieri.lean))
- `Schubert.FinPermutation.twoCoverWeight_sum` ([SchubertSandwich/Permutations/Statistics/TwoCoverWeights.lean](../SchubertSandwich/Permutations/Statistics/TwoCoverWeights.lean))
- `SchubertPolynomial.coinvariantColumn_eq_basis` ([SchubertSandwich/SchubertPolynomials/Products/Pieri.lean](../SchubertSandwich/SchubertPolynomials/Products/Pieri.lean))

### Lemma 2.12 (`lem:sat-cycle`)

Status: **formalized**

- `Sandwich.pieriAllocationReduction_spec` ([SchubertSandwich/Paper/PieriTripleSpec.lean](../SchubertSandwich/Paper/PieriTripleSpec.lean))

### Equation (2.13) (`eq:sat-values`)

Status: **formalized**

- `Sandwich.pieriInitialValues_spec` ([SchubertSandwich/Paper/PieriConstructionSpec.lean](../SchubertSandwich/Paper/PieriConstructionSpec.lean))
- `Sandwich.pieriInitial_opening` ([SchubertSandwich/Paper/PieriPermutations.lean](../SchubertSandwich/Paper/PieriPermutations.lean))
- `Sandwich.pieriInitial_closing` ([SchubertSandwich/Paper/PieriPermutations.lean](../SchubertSandwich/Paper/PieriPermutations.lean))
- `Sandwich.pieriInitial_intermediate` ([SchubertSandwich/Paper/PieriPermutations.lean](../SchubertSandwich/Paper/PieriPermutations.lean))
- `Sandwich.pieriInitial_final` ([SchubertSandwich/Paper/PieriPermutations.lean](../SchubertSandwich/Paper/PieriPermutations.lean))

### Equation (2.14) (`eq:sat-cycle`)

Status: **formalized**

- `Sandwich.pieriTargetCycle_spec` ([SchubertSandwich/Paper/PieriConstructionSpec.lean](../SchubertSandwich/Paper/PieriConstructionSpec.lean))
- `Sandwich.pieriInitial_inv_target` ([SchubertSandwich/Paper/PieriPermutations.lean](../SchubertSandwich/Paper/PieriPermutations.lean))
- `Sandwich.pieriPositionCycle_length` ([SchubertSandwich/Paper/PieriPermutations.lean](../SchubertSandwich/Paper/PieriPermutations.lean))
- `Sandwich.pieriRelative_isCycle` ([SchubertSandwich/Paper/PieriPermutations.lean](../SchubertSandwich/Paper/PieriPermutations.lean))

### Equation (2.15) (`eq:sat-backward-chain`)

Status: **formalized**

- `Sandwich.pieriBackwardChain_spec` ([SchubertSandwich/Paper/PieriReverseChain.lean](../SchubertSandwich/Paper/PieriReverseChain.lean))

### Equation (2.16) (`eq:sat-relative-sequence`)

Status: **formalized**

- `Sandwich.pieriRelativeSequence_spec` ([SchubertSandwich/Paper/PieriReverseChain.lean](../SchubertSandwich/Paper/PieriReverseChain.lean))

### Equation (2.17) (`eq:sat-last-swaps`)

Status: **formalized**

- `Sandwich.pieriBackwardLastSwaps_spec` ([SchubertSandwich/Paper/PieriReverseTail.lean](../SchubertSandwich/Paper/PieriReverseTail.lean))

### Interval matrices (Section 2.3)

Status: **formalized**

- `Permanents.intervalMatrix_spec` ([SchubertSandwich/Permanents/IntervalSpec.lean](../SchubertSandwich/Permanents/IntervalSpec.lean))
- `Permanents.IsIntervalMatrix` ([SchubertSandwich/Permanents/Interval.lean](../SchubertSandwich/Permanents/Interval.lean))
- `Permanents.permanent01_eq_card` ([SchubertSandwich/Permanents/Permanent.lean](../SchubertSandwich/Permanents/Permanent.lean))

### Equation (2.18) (`eq:monk-rule`)

Status: **formalized**

Cited in the paper and proved here for the generic intersection count, by comparing the fibres over $0$ and $\infty$ of a ratio of two Plücker coordinates on one-dimensional intersections of three translated Schubert varieties. The iterated path count is stated for $c^w\_{u,v}$ with $v=s\_{i\_1}\cdots s\_{i\_m}$ and $i\_{t+1}-i\_t\ge2$, the case used with Lemma 2.10.

- `SchubertIntersections.monkRule_spec` ([SchubertSandwich/SchubertIntersections/DivisorCoefficient.lean](../SchubertSandwich/SchubertIntersections/DivisorCoefficient.lean))
- `SchubertPolynomial.monk_expansion` ([SchubertSandwich/SchubertPolynomials/Stability/MonkCoefficients.lean](../SchubertSandwich/SchubertPolynomials/Stability/MonkCoefficients.lean))
- `SchubertIntersections.schubertCoefficient_mul_simple` ([SchubertSandwich/SchubertIntersections/DivisorCoefficient.lean](../SchubertSandwich/SchubertIntersections/DivisorCoefficient.lean))
- `SchubertIntersections.schubertCoefficient_simple_mul` ([SchubertSandwich/SchubertIntersections/DivisorCoefficient.lean](../SchubertSandwich/SchubertIntersections/DivisorCoefficient.lean))
- `SchubertIntersections.schubertCoefficient_eq_card_monkChain` ([SchubertSandwich/SchubertIntersections/DivisorCoefficient.lean](../SchubertSandwich/SchubertIntersections/DivisorCoefficient.lean))
- `SchubertIntersections.schubertCoefficient_cutConvolution` ([SchubertSandwich/SchubertIntersections/MonkCutConvolution.lean](../SchubertSandwich/SchubertIntersections/MonkCutConvolution.lean))
- `Schubert.FinPermutation.MonkCover` ([SchubertSandwich/FlagVarieties/TypeA/Permutations/MonkCovers.lean](../SchubertSandwich/FlagVarieties/TypeA/Permutations/MonkCovers.lean))
- `SchubertIntersections.MonkChain` ([SchubertSandwich/SchubertIntersections/MonkPaths.lean](../SchubertSandwich/SchubertIntersections/MonkPaths.lean))
- `SchubertIntersections.MonkChain.length` ([SchubertSandwich/SchubertIntersections/MonkPaths.lean](../SchubertSandwich/SchubertIntersections/MonkPaths.lean))
- `SchubertIntersections.monkBoundaryDifferential` ([SchubertSandwich/SchubertIntersections/MonkBoundaryDifferential.lean](../SchubertSandwich/SchubertIntersections/MonkBoundaryDifferential.lean))
- `SchubertIntersections.monkBoundaryDifferential_apply` ([SchubertSandwich/SchubertIntersections/MonkBoundaryDifferential.lean](../SchubertSandwich/SchubertIntersections/MonkBoundaryDifferential.lean))
- `SchubertIntersections.monkPencilMember` ([SchubertSandwich/SchubertIntersections/MonkPencilMembers.lean](../SchubertSandwich/SchubertIntersections/MonkPencilMembers.lean))
- `SchubertIntersections.isClosed_monkPencilMember` ([SchubertSandwich/SchubertIntersections/MonkPencilMembers.lean](../SchubertSandwich/SchubertIntersections/MonkPencilMembers.lean))
- `SchubertIntersections.pencilFixedCoordinate` ([SchubertSandwich/SchubertIntersections/PencilLevelSet.lean](../SchubertSandwich/SchubertIntersections/PencilLevelSet.lean))
- `SchubertIntersections.pencilFixedCoordinate_apply` ([SchubertSandwich/SchubertIntersections/PencilLevelSet.lean](../SchubertSandwich/SchubertIntersections/PencilLevelSet.lean))
- `SchubertIntersections.pencilFixedCoordinate_source` ([SchubertSandwich/SchubertIntersections/PencilLevelSet.lean](../SchubertSandwich/SchubertIntersections/PencilLevelSet.lean))
- `SchubertIntersections.pencilFixedCoordinate_target` ([SchubertSandwich/SchubertIntersections/PencilLevelSet.lean](../SchubertSandwich/SchubertIntersections/PencilLevelSet.lean))
- `SchubertIntersections.cellLower` ([SchubertSandwich/SchubertIntersections/CellCoordinates.lean](../SchubertSandwich/SchubertIntersections/CellCoordinates.lean))
- `SchubertIntersections.analyticAt_cellLower` ([SchubertSandwich/SchubertIntersections/CellCoordinates.lean](../SchubertSandwich/SchubertIntersections/CellCoordinates.lean))
- `SchubertIntersections.pluckerBoundaryHomeomorph` ([SchubertSandwich/SchubertIntersections/PluckerBoundaryNeighborhood.lean](../SchubertSandwich/SchubertIntersections/PluckerBoundaryNeighborhood.lean))
- `SchubertIntersections.pluckerBoundaryHomeomorph_apply` ([SchubertSandwich/SchubertIntersections/PluckerBoundaryNeighborhood.lean](../SchubertSandwich/SchubertIntersections/PluckerBoundaryNeighborhood.lean))
- `SchubertIntersections.pluckerBoundaryFlag` ([SchubertSandwich/SchubertIntersections/PluckerBoundaryFlags.lean](../SchubertSandwich/SchubertIntersections/PluckerBoundaryFlags.lean))
- `SchubertIntersections.pluckerBoundaryFlag_mem_divisor_iff` ([SchubertSandwich/SchubertIntersections/PluckerBoundaryNeighborhood.lean](../SchubertSandwich/SchubertIntersections/PluckerBoundaryNeighborhood.lean))
- `SchubertIntersections.pluckerCutCoordinate_cover_zero_iff` ([SchubertSandwich/SchubertIntersections/PluckerCoverSupport.lean](../SchubertSandwich/SchubertIntersections/PluckerCoverSupport.lean))
- `SchubertIntersections.pluckerCutColumns` ([SchubertSandwich/SchubertIntersections/PluckerCurves.lean](../SchubertSandwich/SchubertIntersections/PluckerCurves.lean))
- `SchubertIntersections.pluckerCutColumns_val` ([SchubertSandwich/SchubertIntersections/PluckerCurves.lean](../SchubertSandwich/SchubertIntersections/PluckerCurves.lean))
- `SchubertIntersections.pluckerRootCurve` ([SchubertSandwich/SchubertIntersections/PluckerCoordinates.lean](../SchubertSandwich/SchubertIntersections/PluckerCoordinates.lean))
- `SchubertIntersections.pluckerRootCurve_zero` ([SchubertSandwich/SchubertIntersections/PluckerCoordinates.lean](../SchubertSandwich/SchubertIntersections/PluckerCoordinates.lean))
- `SchubertIntersections.pluckerRootCurve_isUnit_det` ([SchubertSandwich/SchubertIntersections/PluckerCoordinates.lean](../SchubertSandwich/SchubertIntersections/PluckerCoordinates.lean))
- `SchubertIntersections.continuous_pluckerRootCurve` ([SchubertSandwich/SchubertIntersections/PluckerCurves.lean](../SchubertSandwich/SchubertIntersections/PluckerCurves.lean))
- `SchubertIntersections.pluckerCutCoordinate_rootCurve_deriv` ([SchubertSandwich/SchubertIntersections/PluckerCurves.lean](../SchubertSandwich/SchubertIntersections/PluckerCurves.lean))
- `SchubertIntersections.pluckerDivisor` ([SchubertSandwich/SchubertIntersections/PluckerDivisors.lean](../SchubertSandwich/SchubertIntersections/PluckerDivisors.lean))
- `SchubertIntersections.cellFlag_not_mem_pluckerDivisor` ([SchubertSandwich/SchubertIntersections/PluckerDivisors.lean](../SchubertSandwich/SchubertIntersections/PluckerDivisors.lean))
- `SchubertIntersections.pencilUnitCoordinates` ([SchubertSandwich/SchubertIntersections/PluckerPencilCoordinates.lean](../SchubertSandwich/SchubertIntersections/PluckerPencilCoordinates.lean))
- `SchubertIntersections.pencilUnitCoordinates_apply` ([SchubertSandwich/SchubertIntersections/PluckerPencilCoordinates.lean](../SchubertSandwich/SchubertIntersections/PluckerPencilCoordinates.lean))
- `SchubertIntersections.pencilUnitCoordinates_symm` ([SchubertSandwich/SchubertIntersections/PluckerPencilCoordinates.lean](../SchubertSandwich/SchubertIntersections/PluckerPencilCoordinates.lean))
- `SchubertIntersections.pencilDoubleCoordinates` ([SchubertSandwich/SchubertIntersections/PluckerPencilCoordinates.lean](../SchubertSandwich/SchubertIntersections/PluckerPencilCoordinates.lean))
- `SchubertIntersections.pencilDoubleCoordinates_symm` ([SchubertSandwich/SchubertIntersections/PluckerPencilCoordinates.lean](../SchubertSandwich/SchubertIntersections/PluckerPencilCoordinates.lean))
- `SchubertIntersections.AlgebraicIncidence.pencilProjection` ([SchubertSandwich/SchubertIntersections/PluckerPencilScheme.lean](../SchubertSandwich/SchubertIntersections/PluckerPencilScheme.lean))
- `SchubertIntersections.AlgebraicIncidence.isProper_pencilProjection` ([SchubertSandwich/SchubertIntersections/PluckerPencilScheme.lean](../SchubertSandwich/SchubertIntersections/PluckerPencilScheme.lean))
- `SchubertIntersections.AlgebraicIncidence.pencilBadIdeal` ([SchubertSandwich/SchubertIntersections/PluckerPencilCritical.lean](../SchubertSandwich/SchubertIntersections/PluckerPencilCritical.lean))
- `SchubertIntersections.AlgebraicIncidence.mem_pencilBadIdeal_support` ([SchubertSandwich/SchubertIntersections/PluckerPencilCritical.lean](../SchubertSandwich/SchubertIntersections/PluckerPencilCritical.lean))
- `SchubertIntersections.affineClearedPencil` ([SchubertSandwich/SchubertIntersections/PluckerPencilPolynomial.lean](../SchubertSandwich/SchubertIntersections/PluckerPencilPolynomial.lean))
- `SchubertIntersections.affineClearedPencil_self` ([SchubertSandwich/SchubertIntersections/PluckerPencilPolynomial.lean](../SchubertSandwich/SchubertIntersections/PluckerPencilPolynomial.lean))
- `SchubertIntersections.pencilIncidenceHomeomorph` ([SchubertSandwich/SchubertIntersections/PluckerPencilTopology.lean](../SchubertSandwich/SchubertIntersections/PluckerPencilTopology.lean))
- `SchubertIntersections.pencilIncidenceHomeomorph_scalar` ([SchubertSandwich/SchubertIntersections/PluckerPencilTopology.lean](../SchubertSandwich/SchubertIntersections/PluckerPencilTopology.lean))

### Lemma 2.19 (`lem:interval-schubert`)

Status: **formalized**

- `Sandwich.intervalSchubert_spec` ([SchubertSandwich/Paper/IntervalSchubertReduction.lean](../SchubertSandwich/Paper/IntervalSchubertReduction.lean))
- `Sandwich.intervalSchubertMetricReduction` ([SchubertSandwich/Paper/IntervalSchubertReduction.lean](../SchubertSandwich/Paper/IntervalSchubertReduction.lean))
- `Sandwich.intervalSchubertQuery_eq` ([SchubertSandwich/Paper/IntervalSchubertReduction.lean](../SchubertSandwich/Paper/IntervalSchubertReduction.lean))
- `Sandwich.intervalSchubertQuery_nonadjacent` ([SchubertSandwich/Paper/IntervalSchubertCode.lean](../SchubertSandwich/Paper/IntervalSchubertCode.lean))
- `Sandwich.IntervalEndpoints.target_relative_cycleCount` ([SchubertSandwich/Paper/IntervalPermutations.lean](../SchubertSandwich/Paper/IntervalPermutations.lean))
- `Sandwich.IntervalEndpoints.target_relative_sameCycle` ([SchubertSandwich/Paper/IntervalPermutations.lean](../SchubertSandwich/Paper/IntervalPermutations.lean))
- `SchubertIntersections.sameCycle_of_minimal_cycleCount` ([SchubertSandwich/Permutations/Statistics/TranspositionCyclesPaths.lean](../SchubertSandwich/Permutations/Statistics/TranspositionCyclesPaths.lean))
- `SchubertIntersections.cycleCount_swap_join` ([SchubertSandwich/Permutations/Statistics/TranspositionCyclesJoin.lean](../SchubertSandwich/Permutations/Statistics/TranspositionCyclesJoin.lean))
- `SchubertIntersections.cycleCount_swap_split` ([SchubertSandwich/Permutations/Statistics/TranspositionCyclesSplit.lean](../SchubertSandwich/Permutations/Statistics/TranspositionCyclesSplit.lean))
- `Sandwich.intervalSchubertQuery` ([SchubertSandwich/Paper/IntervalSchubertCode.lean](../SchubertSandwich/Paper/IntervalSchubertCode.lean))
- `Sandwich.intervalSchubertQuery_mem_FP` ([SchubertSandwich/Paper/IntervalSchubertCode.lean](../SchubertSandwich/Paper/IntervalSchubertCode.lean))
- `Sandwich.IntervalEndpoints.permanent01_eq_card_intervalChains` ([SchubertSandwich/Paper/IntervalChainCount.lean](../SchubertSandwich/Paper/IntervalChainCount.lean))
- `SchubertIntersections.cycleCount_swap_step` ([SchubertSandwich/Permutations/Statistics/TranspositionCyclesSplit.lean](../SchubertSandwich/Permutations/Statistics/TranspositionCyclesSplit.lean))
- `SchubertIntersections.permutationCycleCount` ([SchubertSandwich/Permutations/Statistics/TranspositionCycles.lean](../SchubertSandwich/Permutations/Statistics/TranspositionCycles.lean))
- `Permanents.matrixUnitAllocationEquiv` ([SchubertSandwich/Permanents/IntervalSpec.lean](../SchubertSandwich/Permanents/IntervalSpec.lean))
- `Permanents.permanent01_eq_unitAllocations` ([SchubertSandwich/Permanents/IntervalSpec.lean](../SchubertSandwich/Permanents/IntervalSpec.lean))
- `Sandwich.IntervalEndpoints.intervalAllocationEquiv` ([SchubertSandwich/Paper/IntervalChainCount.lean](../SchubertSandwich/Paper/IntervalChainCount.lean))

### The permanent as a 3-CNF count (Section 2.3)

Status: **formalized**

The parsimonious reduction to $3$-CNF, cited in the paper from Welsh, is proved here by repeatedly replacing two literals of a long clause by a fresh variable forced to equal their disjunction.

- `Permanents.permanentThreeCNF_spec` ([SchubertSandwich/Permanents/MatrixCNFCode.lean](../SchubertSandwich/Permanents/MatrixCNFCode.lean))
- `Permanents.threeCNFCode_spec` ([SchubertSandwich/Permanents/MatrixCNFWrite.lean](../SchubertSandwich/Permanents/MatrixCNFWrite.lean))
- `Permanents.matrixMatchingCNF_nil_mem` ([SchubertSandwich/Permanents/MatrixCNFMatching.lean](../SchubertSandwich/Permanents/MatrixCNFMatching.lean))
- `Permanents.matrixCNFCode_count` ([SchubertSandwich/Permanents/MatrixCNFCode.lean](../SchubertSandwich/Permanents/MatrixCNFCode.lean))

### Labeled places (Section 2.3)

Status: **formalized**

- `Permanents.AllocationIntervals.labeledPlaces_spec` ([SchubertSandwich/Permanents/AllocationMatrix.lean](../SchubertSandwich/Permanents/AllocationMatrix.lean))

### Equation (2.20) (`eq:allocation-permanent`)

Status: **formalized**

- `Permanents.AllocationIntervals.permanent_eq` ([SchubertSandwich/Permanents/AllocationMatrix.lean](../SchubertSandwich/Permanents/AllocationMatrix.lean))
- `Permanents.AllocationIntervals.isIntervalMatrix` ([SchubertSandwich/Permanents/AllocationMatrix.lean](../SchubertSandwich/Permanents/AllocationMatrix.lean))
- `Permanents.allocationMatrixCode_mem_FP` ([SchubertSandwich/Permanents/AllocationMatrixFP.lean](../SchubertSandwich/Permanents/AllocationMatrixFP.lean))

### Zero-one permanent completeness (Section 2.3)

Status: **formalized**

Cited in the paper and proved here: a parsimonious Cook–Levin reduction to CNF, Valiant's signed cycle-cover construction with XOR gadgets, and one zero-one query in which each signed entry is replaced by its residue modulo a power of two exceeding twice the absolute value of the permanent, realized by binary weight gadgets, the answer being read as a symmetric residue.

- `Permanents.perm01_metric_complete` ([SchubertSandwich/Permanents/ValiantHardness.lean](../SchubertSandwich/Permanents/ValiantHardness.lean))
- `Permanents.perm01_metric_hard` ([SchubertSandwich/Permanents/ValiantHardness.lean](../SchubertSandwich/Permanents/ValiantHardness.lean))
- `Permanents.signedPermanent_metric_hard` ([SchubertSandwich/Permanents/ValiantHardness.lean](../SchubertSandwich/Permanents/ValiantHardness.lean))
- `Permanents.signedPermanentMetricReduction` ([SchubertSandwich/Permanents/SignedPermanentMetric.lean](../SchubertSandwich/Permanents/SignedPermanentMetric.lean))
- `Permanents.boundedCNFCount_metric_hard` ([SchubertSandwich/Permanents/CountingCookLevinReduction.lean](../SchubertSandwich/Permanents/CountingCookLevinReduction.lean))
- `Permanents.countingCookLevinQuery_mem_FP` ([SchubertSandwich/Permanents/CountingCookLevinEncoding.lean](../SchubertSandwich/Permanents/CountingCookLevinEncoding.lean))
- `Permanents.countingCookLevinQuery` ([SchubertSandwich/Permanents/CountingCookLevinEncoding.lean](../SchubertSandwich/Permanents/CountingCookLevinEncoding.lean))
- `Permanents.countingCookLevinQuery_count` ([SchubertSandwich/Permanents/CountingCookLevinEncoding.lean](../SchubertSandwich/Permanents/CountingCookLevinEncoding.lean))
- `Permanents.countCNF_le` ([SchubertSandwich/Permanents/CountingCookLevinPadding.lean](../SchubertSandwich/Permanents/CountingCookLevinPadding.lean))
- `Permanents.countCNF` ([SchubertSandwich/Permanents/CountingCookLevinPadding.lean](../SchubertSandwich/Permanents/CountingCookLevinPadding.lean))
- `Permanents.cookLevinSlot_card` ([SchubertSandwich/Permanents/CountingCookLevinSlots.lean](../SchubertSandwich/Permanents/CountingCookLevinSlots.lean))
- `Permanents.CookLevinSlot` ([SchubertSandwich/Permanents/CountingCookLevinSlots.lean](../SchubertSandwich/Permanents/CountingCookLevinSlots.lean))
- `Permanents.variableCycle_permanent` ([SchubertSandwich/Permanents/ValiantCyclePermanent.lean](../SchubertSandwich/Permanents/ValiantCyclePermanent.lean))
- `Permanents.loopCycleMatrix` ([SchubertSandwich/Permanents/ValiantCyclePermanent.lean](../SchubertSandwich/Permanents/ValiantCyclePermanent.lean))
- `Permanents.clauseCycle_permanent` ([SchubertSandwich/Permanents/ValiantCyclePermanent.lean](../SchubertSandwich/Permanents/ValiantCyclePermanent.lean))
- `Permanents.valiantOrder_eq` ([SchubertSandwich/Permanents/ValiantGraphCode.lean](../SchubertSandwich/Permanents/ValiantGraphCode.lean))
- `Permanents.valiantOrder` ([SchubertSandwich/Permanents/ValiantGraphCode.lean](../SchubertSandwich/Permanents/ValiantGraphCode.lean))
- `Permanents.xorPortMatrix_permanent` ([SchubertSandwich/Permanents/ValiantXor.lean](../SchubertSandwich/Permanents/ValiantXor.lean))
- `Permanents.xorPortMatrix` ([SchubertSandwich/Permanents/ValiantXor.lean](../SchubertSandwich/Permanents/ValiantXor.lean))
- `Permanents.xorPortMatrix_both` ([SchubertSandwich/Permanents/ValiantXor.lean](../SchubertSandwich/Permanents/ValiantXor.lean))
- `Permanents.xorPortMatrix_single` ([SchubertSandwich/Permanents/ValiantXor.lean](../SchubertSandwich/Permanents/ValiantXor.lean))
- `Permanents.card_binaryExpansion` ([SchubertSandwich/Permanents/WeightedBinary.lean](../SchubertSandwich/Permanents/WeightedBinary.lean))
- `Permanents.BinaryExpansionIndex` ([SchubertSandwich/Permanents/WeightedBinary.lean](../SchubertSandwich/Permanents/WeightedBinary.lean))
- `Permanents.controlledMatrix_forceRow` ([SchubertSandwich/Permanents/WeightedControlled.lean](../SchubertSandwich/Permanents/WeightedControlled.lean))
- `Permanents.controlledMatrix` ([SchubertSandwich/Permanents/WeightedControlled.lean](../SchubertSandwich/Permanents/WeightedControlled.lean))
- `Permanents.weightedEntry_code` ([SchubertSandwich/Permanents/WeightedEncodingRead.lean](../SchubertSandwich/Permanents/WeightedEncodingRead.lean))
- `Permanents.weightedMatrixCode` ([SchubertSandwich/Permanents/WeightedEncoding.lean](../SchubertSandwich/Permanents/WeightedEncoding.lean))
- `Permanents.weightedToZeroOne_valid` ([SchubertSandwich/Permanents/WeightedReduction.lean](../SchubertSandwich/Permanents/WeightedReduction.lean))
- `Permanents.weightedToZeroOne` ([SchubertSandwich/Permanents/WeightedGraphFP.lean](../SchubertSandwich/Permanents/WeightedGraphFP.lean))
- `Permanents.weightedToZeroOne_order` ([SchubertSandwich/Permanents/WeightedReduction.lean](../SchubertSandwich/Permanents/WeightedReduction.lean))
- `Permanents.optionAppendEquiv_some` ([SchubertSandwich/Permanents/WeightedEnumeration.lean](../SchubertSandwich/Permanents/WeightedEnumeration.lean))
- `Permanents.optionAppendEquiv` ([SchubertSandwich/Permanents/WeightedEnumeration.lean](../SchubertSandwich/Permanents/WeightedEnumeration.lean))
- `Permanents.optionAppendEquiv_none` ([SchubertSandwich/Permanents/WeightedEnumeration.lean](../SchubertSandwich/Permanents/WeightedEnumeration.lean))
- `Permanents.boundedCNFCount` ([SchubertSandwich/Permanents/CountingCookLevinEncoding.lean](../SchubertSandwich/Permanents/CountingCookLevinEncoding.lean))

### Monk inputs are in $\\#\mathrm{P}$ (Section 2.3)

Status: **formalized**

- `Sandwich.restrictedSchubertSharpP_spec` ([SchubertSandwich/Paper/RestrictedSchubertCounting.lean](../SchubertSandwich/Paper/RestrictedSchubertCounting.lean))
- `Sandwich.nonadjacentSchubertCode_iff_descents` ([SchubertSandwich/Paper/NonadjacentDescents.lean](../SchubertSandwich/Paper/NonadjacentDescents.lean))
- `Sandwich.compactPathVerifier_mem_P` ([SchubertSandwich/Paper/RestrictedPathCompactEquiv.lean](../SchubertSandwich/Paper/RestrictedPathCompactEquiv.lean))
- `Sandwich.restrictedWitnessCount_eq_card_chains` ([SchubertSandwich/Paper/RestrictedPathCounts.lean](../SchubertSandwich/Paper/RestrictedPathCounts.lean))
- `Sandwich.restrictedWitnessCount_of_not_mem` ([SchubertSandwich/Paper/RestrictedPathCounts.lean](../SchubertSandwich/Paper/RestrictedPathCounts.lean))
- `Sandwich.compactPathEquiv` ([SchubertSandwich/Paper/RestrictedPathCompactEquiv.lean](../SchubertSandwich/Paper/RestrictedPathCompactEquiv.lean))

### Low bits and integer permanents (Section 2.3)

Status: **not formalized**

Not formalized: the argument rests on Valiant's algorithm computing the permanent modulo $2^k$, which is not proved here.


### Haar measure (Section 3)

Status: **formalized**

- `CompactIncidence.unitaryHaar_spec` ([SchubertSandwich/CompactIncidence/UnitaryHaarSpec.lean](../SchubertSandwich/CompactIncidence/UnitaryHaarSpec.lean))
- `CompactIncidence.unitaryHaar` ([SchubertSandwich/CompactIncidence/UnitaryHaar.lean](../SchubertSandwich/CompactIncidence/UnitaryHaar.lean))
- `CompactIncidence.unitaryPairHaar` ([SchubertSandwich/CompactIncidence/UnitaryHaar.lean](../SchubertSandwich/CompactIncidence/UnitaryHaar.lean))

### Unitary frames of flags (Section 3)

Status: **formalized**

- `CompactIncidence.unitaryFrames_spec` ([SchubertSandwich/CompactIncidence/UnitaryFrameSpec.lean](../SchubertSandwich/CompactIncidence/UnitaryFrameSpec.lean))
- `SchubertIntersections.unitaryFlag` ([SchubertSandwich/SchubertIntersections/FrameFlags.lean](../SchubertSandwich/SchubertIntersections/FrameFlags.lean))
- `SchubertIntersections.unitaryFlag_stepNat` ([SchubertSandwich/SchubertIntersections/FrameFlags.lean](../SchubertSandwich/SchubertIntersections/FrameFlags.lean))
- `SchubertIntersections.unitaryFlag_surjective` ([SchubertSandwich/SchubertIntersections/FrameFlags.lean](../SchubertSandwich/SchubertIntersections/FrameFlags.lean))
- `SchubertIntersections.existsUnique_diagonal_frame` ([SchubertSandwich/SchubertIntersections/FrameEquality.lean](../SchubertSandwich/SchubertIntersections/FrameEquality.lean))

### The incidence space (Section 3.1)

Status: **formalized**

- `CompactIncidence.incidenceSpace_spec` ([SchubertSandwich/CompactIncidence/PolarStatementForms.lean](../SchubertSandwich/CompactIncidence/PolarStatementForms.lean))
- `CompactIncidence.SchubertIncidenceSpace` ([SchubertSandwich/CompactIncidence/IncidenceSpace.lean](../SchubertSandwich/CompactIncidence/IncidenceSpace.lean))
- `CompactIncidence.unitarySchubertIntersection` ([SchubertSandwich/CompactIncidence/IncidenceSpace.lean](../SchubertSandwich/CompactIncidence/IncidenceSpace.lean))
- `CompactIncidence.incidenceTarget` ([SchubertSandwich/CompactIncidence/IncidenceSpace.lean](../SchubertSandwich/CompactIncidence/IncidenceSpace.lean))
- `CompactIncidence.incidenceFlag` ([SchubertSandwich/CompactIncidence/IncidenceSpace.lean](../SchubertSandwich/CompactIncidence/IncidenceSpace.lean))
- `CompactIncidence.incidenceTargetFiberEquiv` ([SchubertSandwich/CompactIncidence/IncidenceSpace.lean](../SchubertSandwich/CompactIncidence/IncidenceSpace.lean))

### Lemma 3.1 (`lem:intersection-count`)

Status: **formalized**

Here each point of the intersection is reduced in the sense that it is a simple root of the incidence equations in open-cell coordinates.

- `CompactIncidence.unitaryIntersectionCount_spec` ([SchubertSandwich/CompactIncidence/UnitaryIntersectionCount.lean](../SchubertSandwich/CompactIncidence/UnitaryIntersectionCount.lean))

### Generic translates are transverse (Section 3.1)

Status: **formalized**

Cited in the paper and proved here without Kleiman's theorem, by Sard's theorem for the polynomial incidence map in open-cell and upper-triangular coordinates, whose source and target have equal dimension, and by a dimension count showing that boundary incidences have null parameter images. Each point counts once toward $c^w\_{u,v}$ because $c^w\_{u,v}$ is here the generic number of points, not the intersection number $\int\sigma\_u\sigma\_v\sigma\_{w\_0w}$.

- `SchubertIntersections.genericIntersection_spec` ([SchubertSandwich/SchubertIntersections/GenericIntersectionSpec.lean](../SchubertSandwich/SchubertIntersections/GenericIntersectionSpec.lean))
- `SchubertIntersections.twoMapTransversality` ([SchubertSandwich/SchubertIntersections/TwoMapTransversality.lean](../SchubertSandwich/SchubertIntersections/TwoMapTransversality.lean))
- `SchubertIntersections.diagonalProduct_cells_coordinates` ([SchubertSandwich/SchubertIntersections/TwoMapCellCoordinates.lean](../SchubertSandwich/SchubertIntersections/TwoMapCellCoordinates.lean))
- `SchubertIntersections.diagonalProduct_regular_coordinates` ([SchubertSandwich/SchubertIntersections/TwoMapTransversality.lean](../SchubertSandwich/SchubertIntersections/TwoMapTransversality.lean))
- `FlagVarieties.Foundations.QuotientCharts.matrixEvaluationEquiv` ([SchubertSandwich/FlagVarieties/Foundations/Flags/MatrixChartParameters.lean](../SchubertSandwich/FlagVarieties/Foundations/Flags/MatrixChartParameters.lean))
- `FlagVarieties.Foundations.QuotientCharts.matrixEvaluationEquiv_apply` ([SchubertSandwich/FlagVarieties/Foundations/Flags/MatrixChartParameters.lean](../SchubertSandwich/FlagVarieties/Foundations/Flags/MatrixChartParameters.lean))
- `FlagVarieties.Foundations.QuotientCharts.selectedCoordinateEquiv` ([SchubertSandwich/FlagVarieties/Foundations/Flags/SelectedCoordinateChart.lean](../SchubertSandwich/FlagVarieties/Foundations/Flags/SelectedCoordinateChart.lean))
- `FlagVarieties.Foundations.QuotientCharts.selectedCoordinateEquiv_snd` ([SchubertSandwich/FlagVarieties/Foundations/Flags/SelectedCoordinateChart.lean](../SchubertSandwich/FlagVarieties/Foundations/Flags/SelectedCoordinateChart.lean))
- `FlagVarieties.Foundations.QuotientCharts.firstCoordinates` ([SchubertSandwich/FlagVarieties/Foundations/Flags/QuotientChart.lean](../SchubertSandwich/FlagVarieties/Foundations/Flags/QuotientChart.lean))
- `FlagVarieties.Foundations.QuotientCharts.globalLocallyFreeQuotientMorphism` ([SchubertSandwich/FlagVarieties/Foundations/Schemes/GlobalLocallyFreeQuotient.lean](../SchubertSandwich/FlagVarieties/Foundations/Schemes/GlobalLocallyFreeQuotient.lean))
- `FlagVarieties.Foundations.QuotientCharts.kernelGraph` ([SchubertSandwich/FlagVarieties/Foundations/Flags/QuotientChartBaseChange.lean](../SchubertSandwich/FlagVarieties/Foundations/Flags/QuotientChartBaseChange.lean))
- `FlagVarieties.Foundations.QuotientCharts.normalizedMap` ([SchubertSandwich/FlagVarieties/Foundations/Flags/QuotientChart.lean](../SchubertSandwich/FlagVarieties/Foundations/Flags/QuotientChart.lean))
- `FlagVarieties.Foundations.QuotientCharts.selectedChartSchemeToSpec` ([SchubertSandwich/FlagVarieties/Foundations/Schemes/SelectedChartSchemeStructure.lean](../SchubertSandwich/FlagVarieties/Foundations/Schemes/SelectedChartSchemeStructure.lean))
- `FlagVarieties.Foundations.QuotientCharts.selectedFlagChartScheme` ([SchubertSandwich/FlagVarieties/Foundations/Schemes/SelectedFlagChartGlueData.lean](../SchubertSandwich/FlagVarieties/Foundations/Schemes/SelectedFlagChartGlueData.lean))
- `FlagVarieties.Foundations.QuotientCharts.selectedFlagIncidenceChartInclusion` ([SchubertSandwich/FlagVarieties/Foundations/Schemes/SelectedFlagIncidenceChart.lean](../SchubertSandwich/FlagVarieties/Foundations/Schemes/SelectedFlagIncidenceChart.lean))
- `FlagVarieties.Foundations.QuotientCharts.selectedFlagIncidenceIdeal` ([SchubertSandwich/FlagVarieties/Foundations/Flags/SelectedFlagChartIdeal.lean](../SchubertSandwich/FlagVarieties/Foundations/Flags/SelectedFlagChartIdeal.lean))
- `FlagVarieties.Foundations.QuotientCharts.transition` ([SchubertSandwich/FlagVarieties/Foundations/Flags/QuotientChartTransition.lean](../SchubertSandwich/FlagVarieties/Foundations/Flags/QuotientChartTransition.lean))
- `FlagVarieties.Foundations.QuotientPair.orderedQuotientSectionPair` ([SchubertSandwich/FlagVarieties/Foundations/Schemes/QuotientSheafOrderedSections.lean](../SchubertSandwich/FlagVarieties/Foundations/Schemes/QuotientSheafOrderedSections.lean))
- `FlagVarieties.bigCellFunction` ([SchubertSandwich/FlagVarieties/Charts/BigCellFunction.lean](../SchubertSandwich/FlagVarieties/Charts/BigCellFunction.lean))
- `FlagVarieties.bigCellSection` ([SchubertSandwich/FlagVarieties/Charts/BigCell.lean](../SchubertSandwich/FlagVarieties/Charts/BigCell.lean))
- `FlagVarieties.bigCellTrivialization` ([SchubertSandwich/FlagVarieties/Charts/Trivialization.lean](../SchubertSandwich/FlagVarieties/Charts/Trivialization.lean))
- `FlagVarieties.schubertUnion` ([SchubertSandwich/FlagVarieties/Schubert/Basic.lean](../SchubertSandwich/FlagVarieties/Schubert/Basic.lean))
- `Schubert.Geometry.CompleteFlag` ([SchubertSandwich/FlagVarieties/Foundations/Geometry/CompleteFlag.lean](../SchubertSandwich/FlagVarieties/Foundations/Geometry/CompleteFlag.lean))
- `SchubertIntersections.AlgebraicIncidence.chartFlag₁` ([SchubertSandwich/SchubertIntersections/IncidenceCharts.lean](../SchubertSandwich/SchubertIntersections/IncidenceCharts.lean))
- `SchubertIntersections.AlgebraicIncidence.chartFlag₂` ([SchubertSandwich/SchubertIntersections/IncidenceCharts.lean](../SchubertSandwich/SchubertIntersections/IncidenceCharts.lean))
- `SchubertIntersections.AlgebraicIncidence.chartFlag₃` ([SchubertSandwich/SchubertIntersections/IncidenceCharts.lean](../SchubertSandwich/SchubertIntersections/IncidenceCharts.lean))
- `SchubertIntersections.boundaryParameters` ([SchubertSandwich/SchubertIntersections/BoundaryImages.lean](../SchubertSandwich/SchubertIntersections/BoundaryImages.lean))
- `SchubertIntersections.cellIncidenceSchubertPoint` ([SchubertSandwich/SchubertIntersections/SchubertIncidenceCharts.lean](../SchubertSandwich/SchubertIntersections/SchubertIncidenceCharts.lean))
- `SchubertIntersections.exceptionalParameterLocus` ([SchubertSandwich/SchubertIntersections/ExceptionalParameters.lean](../SchubertSandwich/SchubertIntersections/ExceptionalParameters.lean))
- `SchubertIntersections.upperMatrixLinear` ([SchubertSandwich/SchubertIntersections/UpperCoordinates.lean](../SchubertSandwich/SchubertIntersections/UpperCoordinates.lean))
- `FlagVarieties.bigCellSection_orbitMap` ([SchubertSandwich/FlagVarieties/Charts/BigCell.lean](../SchubertSandwich/FlagVarieties/Charts/BigCell.lean))
- `FlagVarieties.span_bigCellFunction` ([SchubertSandwich/FlagVarieties/Charts/Cover.lean](../SchubertSandwich/FlagVarieties/Charts/Cover.lean))
- `FlagVarieties.bigCellTrivialization_algebraMap` ([SchubertSandwich/FlagVarieties/Charts/Trivialization.lean](../SchubertSandwich/FlagVarieties/Charts/Trivialization.lean))
- `FlagVarieties.Foundations.QuotientCharts.toMatrix_transition_adjugate` ([SchubertSandwich/FlagVarieties/Foundations/Flags/MatrixChartTransitionFormula.lean](../SchubertSandwich/FlagVarieties/Foundations/Flags/MatrixChartTransitionFormula.lean))
- `FlagVarieties.Foundations.QuotientCharts.normalizedMap_apply` ([SchubertSandwich/FlagVarieties/Foundations/Flags/QuotientChart.lean](../SchubertSandwich/FlagVarieties/Foundations/Flags/QuotientChart.lean))
- `FlagVarieties.Foundations.QuotientCharts.firstCoordinates_apply` ([SchubertSandwich/FlagVarieties/Foundations/Flags/QuotientChart.lean](../SchubertSandwich/FlagVarieties/Foundations/Flags/QuotientChart.lean))
- `FlagVarieties.Foundations.QuotientCharts.existsUnique_normalizedMap` ([SchubertSandwich/FlagVarieties/Foundations/Flags/QuotientChart.lean](../SchubertSandwich/FlagVarieties/Foundations/Flags/QuotientChart.lean))
- `FlagVarieties.Foundations.QuotientCharts.kernelGraph_apply` ([SchubertSandwich/FlagVarieties/Foundations/Flags/QuotientChartBaseChange.lean](../SchubertSandwich/FlagVarieties/Foundations/Flags/QuotientChartBaseChange.lean))
- `FlagVarieties.Foundations.QuotientCharts.normalizedMap_baseChange` ([SchubertSandwich/FlagVarieties/Foundations/Flags/QuotientChartBaseChange.lean](../SchubertSandwich/FlagVarieties/Foundations/Flags/QuotientChartBaseChange.lean))
- `FlagVarieties.Foundations.QuotientCharts.coefficients_transport` ([SchubertSandwich/FlagVarieties/Foundations/Flags/QuotientChartTransition.lean](../SchubertSandwich/FlagVarieties/Foundations/Flags/QuotientChartTransition.lean))
- `FlagVarieties.Foundations.QuotientCharts.selectedFlagChart_exists_local` ([SchubertSandwich/FlagVarieties/Foundations/Flags/SelectedFlagChartRecovery.lean](../SchubertSandwich/FlagVarieties/Foundations/Flags/SelectedFlagChartRecovery.lean))
- `FlagVarieties.Foundations.QuotientCharts.globalLocallyFreeUniversal_existsUnique` ([SchubertSandwich/FlagVarieties/Foundations/Schemes/GlobalLocallyFreeQuotient.lean](../SchubertSandwich/FlagVarieties/Foundations/Schemes/GlobalLocallyFreeQuotient.lean))
- `FlagVarieties.Foundations.QuotientPair.orderedQuotientSectionPair_apply` ([SchubertSandwich/FlagVarieties/Foundations/Schemes/QuotientSheafOrderedSections.lean](../SchubertSandwich/FlagVarieties/Foundations/Schemes/QuotientSheafOrderedSections.lean))
- `FlagVarieties.Foundations.QuotientCharts.selectedChartSchemeToSpec_quasiCompact` ([SchubertSandwich/FlagVarieties/Foundations/Schemes/SelectedChartFiniteType.lean](../SchubertSandwich/FlagVarieties/Foundations/Schemes/SelectedChartFiniteType.lean))
- `FlagVarieties.Foundations.QuotientCharts.selectedFlagChartScheme_jacobsonSpace` ([SchubertSandwich/FlagVarieties/Foundations/Schemes/SelectedFlagFiniteType.lean](../SchubertSandwich/FlagVarieties/Foundations/Schemes/SelectedFlagFiniteType.lean))
- `FlagVarieties.Foundations.QuotientCharts.SelectedFlag.incidenceChart_closedImmersion` ([SchubertSandwich/FlagVarieties/Foundations/Schemes/SelectedFlagIncidenceChart.lean](../SchubertSandwich/FlagVarieties/Foundations/Schemes/SelectedFlagIncidenceChart.lean))
- `FlagVarieties.schubertUnion_singleton` ([SchubertSandwich/FlagVarieties/Schubert/Basic.lean](../SchubertSandwich/FlagVarieties/Schubert/Basic.lean))
- `FlagVarieties.schubertUnion_union` ([SchubertSandwich/FlagVarieties/Schubert/Basic.lean](../SchubertSandwich/FlagVarieties/Schubert/Basic.lean))
- `SchubertIntersections.isClosed_boundaryParameters` ([SchubertSandwich/SchubertIntersections/BoundaryImages.lean](../SchubertSandwich/SchubertIntersections/BoundaryImages.lean))
- `SchubertIntersections.isClosed_setOf_flag_inf_finrank_ge` ([SchubertSandwich/SchubertIntersections/FlagRankLoci.lean](../SchubertSandwich/SchubertIntersections/FlagRankLoci.lean))
- `SchubertIntersections.exceptionalParameterLocus_ne_univ` ([SchubertSandwich/SchubertIntersections/GoodParameters.lean](../SchubertSandwich/SchubertIntersections/GoodParameters.lean))
- `SchubertIntersections.AlgebraicIncidence.chartFlag₁_bigCellChart` ([SchubertSandwich/SchubertIntersections/IncidenceCharts.lean](../SchubertSandwich/SchubertIntersections/IncidenceCharts.lean))
- `SchubertIntersections.AlgebraicIncidence.chartFlag₂_bigCellChart` ([SchubertSandwich/SchubertIntersections/IncidenceCharts.lean](../SchubertSandwich/SchubertIntersections/IncidenceCharts.lean))
- `SchubertIntersections.AlgebraicIncidence.chartFlag₃_bigCellChart` ([SchubertSandwich/SchubertIntersections/IncidenceCharts.lean](../SchubertSandwich/SchubertIntersections/IncidenceCharts.lean))
- `SchubertIntersections.cellIncidenceSchubertPoint.projection` ([SchubertSandwich/SchubertIntersections/SchubertIncidenceCharts.lean](../SchubertSandwich/SchubertIntersections/SchubertIncidenceCharts.lean))
- `SchubertIntersections.analyticOnNhd_upperMatrixLinear` ([SchubertSandwich/SchubertIntersections/UpperCoordinates.lean](../SchubertSandwich/SchubertIntersections/UpperCoordinates.lean))

### Haar-almost every unitary pair is general (Section 3.1)

Status: **formalized**

Cited in the paper from Serre and proved here for $U(n)^2\subset\mathrm{GL}\_n(\mathbb C)^2$: a proper Zariski-closed set meets $U(n)^2$ in an analytic set with empty interior, by Zariski density of $U(n)^2$, and such a set is Haar-null because zero sets of nonzero real-analytic functions are null.

- `CompactIncidence.unitaryZariskiGeneral_spec` ([SchubertSandwich/CompactIncidence/PolarStatementForms.lean](../SchubertSandwich/CompactIncidence/PolarStatementForms.lean))
- `CompactIncidence.measure_unitaryPair_zariskiLocus` ([SchubertSandwich/CompactIncidence/UnitaryPolynomialNullity.lean](../SchubertSandwich/CompactIncidence/UnitaryPolynomialNullity.lean))
- `CompactIncidence.matrixPairZariskiLocus` ([SchubertSandwich/CompactIncidence/UnitaryPolynomialNullity.lean](../SchubertSandwich/CompactIncidence/UnitaryPolynomialNullity.lean))
- `CompactIncidence.measure_unitaryPair_entire_zero` ([SchubertSandwich/CompactIncidence/UnitaryZariskiNullity.lean](../SchubertSandwich/CompactIncidence/UnitaryZariskiNullity.lean))

### Equation (3.2) (`eq:fiber-flags`)

Status: **formalized**

- `CompactIncidence.mem_unitarySchubertIntersection_iff` ([SchubertSandwich/CompactIncidence/IncidenceSpace.lean](../SchubertSandwich/CompactIncidence/IncidenceSpace.lean))

### The parametrization $\mathrm{par}$ (Section 3.1)

Status: **formalized**

Here a point of $\Omega$ lists all radii $r\_{a,f}$, then all angles $\theta\_{a,f}$, each block in the order of the three words, then the $\alpha\_j$ and then the $\beta\_j$; the cubes and witness strings of Sections 4 and 5 use this order of coordinates.

- `CompactIncidence.polarParametrization_spec` ([SchubertSandwich/CompactIncidence/PolarStatementForms.lean](../SchubertSandwich/CompactIncidence/PolarStatementForms.lean))
- `CompactIncidence.PolarParameterSpace` ([SchubertSandwich/CompactIncidence/PolarParameterSpace.lean](../SchubertSandwich/CompactIncidence/PolarParameterSpace.lean))
- `CompactIncidence.polarParameterInterior` ([SchubertSandwich/CompactIncidence/PolarParameterSpace.lean](../SchubertSandwich/CompactIncidence/PolarParameterSpace.lean))
- `CompactIncidence.incidencePar` ([SchubertSandwich/CompactIncidence/IncidenceSpace.lean](../SchubertSandwich/CompactIncidence/IncidenceSpace.lean))

### Equation (3.3) (`eq:sc-rotation`)

Status: **formalized**

- `CompactIncidence.rotationDisplay_spec` ([SchubertSandwich/CompactIncidence/CompactMapSpec.lean](../SchubertSandwich/CompactIncidence/CompactMapSpec.lean))
- `RationalRotations.rotationBlock_eq_smul` ([SchubertSandwich/RationalRotations/Block.lean](../SchubertSandwich/RationalRotations/Block.lean))

### Equation (3.4a) (`eq:word-matrices`)

Status: **formalized**

- `CompactIncidence.wordMatrices_spec` ([SchubertSandwich/CompactIncidence/WordMatricesSpec.lean](../SchubertSandwich/CompactIncidence/WordMatricesSpec.lean))

### Equation (3.4b) (`eq:compact-map`)

Status: **formalized**

- `CompactIncidence.incidencePar_display` ([SchubertSandwich/CompactIncidence/PolarStatementForms.lean](../SchubertSandwich/CompactIncidence/PolarStatementForms.lean))
- `CompactIncidence.incidencePar_wrap` ([SchubertSandwich/CompactIncidence/IncidenceSpace.lean](../SchubertSandwich/CompactIncidence/IncidenceSpace.lean))

### Lemma 3.5 (`lem:word-coordinates`)

Status: **formalized**

- `CompactIncidence.rotationWordPolarFlag_spec` ([SchubertSandwich/CompactIncidence/WordPolarCoordinates.lean](../SchubertSandwich/CompactIncidence/WordPolarCoordinates.lean))
- `CompactIncidence.rotationWordPolarFlag` ([SchubertSandwich/CompactIncidence/WordPolarCoordinates.lean](../SchubertSandwich/CompactIncidence/WordPolarCoordinates.lean))

### Bott–Samelson images (Section 3.1)

Status: **formalized**

Cited in the paper and proved here, by covering each cell of the Schubert variety with a reduced subword of the given word, the omitted disk coordinates being zero.

- `CompactIncidence.bottSamelsonImages_spec` ([SchubertSandwich/CompactIncidence/BottSamelsonSpec.lean](../SchubertSandwich/CompactIncidence/BottSamelsonSpec.lean))
- `CompactIncidence.diskWordFlag_closedImage_eq_schubertSet` ([SchubertSandwich/CompactIncidence/DiskImage.lean](../SchubertSandwich/CompactIncidence/DiskImage.lean))
- `RationalRotations.projectiveParameter_bijective` ([SchubertSandwich/RationalRotations/Projective.lean](../SchubertSandwich/RationalRotations/Projective.lean))
- `RationalRotations.rotationBlock_unit_circle_first_column` ([SchubertSandwich/RationalRotations/Projective.lean](../SchubertSandwich/RationalRotations/Projective.lean))
- `FlagVarieties.Foundations.TypeA.insertIndexEquiv` ([SchubertSandwich/FlagVarieties/Foundations/TypeA/MatrixBruhatDecompositionIndex.lean](../SchubertSandwich/FlagVarieties/Foundations/TypeA/MatrixBruhatDecompositionIndex.lean))
- `Schubert.FinPermutation.StrongBruhatLT` ([SchubertSandwich/FlagVarieties/TypeA/Permutations/BruhatCovers.lean](../SchubertSandwich/FlagVarieties/TypeA/Permutations/BruhatCovers.lean))
- `Schubert.FinPermutation.applyRightAdjacentWord` ([SchubertSandwich/FlagVarieties/TypeA/Permutations/AdjacentWordLength.lean](../SchubertSandwich/FlagVarieties/TypeA/Permutations/AdjacentWordLength.lean))
- `CompactIncidence.diskRotationUnit` ([SchubertSandwich/CompactIncidence/BruhatFactorization.lean](../SchubertSandwich/CompactIncidence/BruhatFactorization.lean))
- `CompactIncidence.diskWord` ([SchubertSandwich/CompactIncidence/DiskWord.lean](../SchubertSandwich/CompactIncidence/DiskWord.lean))
- `CompactIncidence.diskWordUnit` ([SchubertSandwich/CompactIncidence/DiskWord.lean](../SchubertSandwich/CompactIncidence/DiskWord.lean))
- `RationalRotations.bruhatParameter` ([SchubertSandwich/RationalRotations/Block.lean](../SchubertSandwich/RationalRotations/Block.lean))
- `SchubertIntersections.cellFlag` ([SchubertSandwich/SchubertIntersections/CellCoordinates.lean](../SchubertSandwich/SchubertIntersections/CellCoordinates.lean))
- `SchubertIntersections.cellFrame` ([SchubertSandwich/SchubertIntersections/CellFrames.lean](../SchubertSandwich/SchubertIntersections/CellFrames.lean))
- `SchubertIntersections.rankBoundSet` ([SchubertSandwich/SchubertIntersections/RankBounds.lean](../SchubertSandwich/SchubertIntersections/RankBounds.lean))
- `FlagVarieties.Foundations.TypeA.insertIndexEquiv_inr` ([SchubertSandwich/FlagVarieties/Foundations/TypeA/MatrixBruhatDecompositionIndex.lean](../SchubertSandwich/FlagVarieties/Foundations/TypeA/MatrixBruhatDecompositionIndex.lean))
- `Schubert.FinPermutation.applyRightAdjacentWord_nil` ([SchubertSandwich/FlagVarieties/TypeA/Permutations/AdjacentWordLength.lean](../SchubertSandwich/FlagVarieties/TypeA/Permutations/AdjacentWordLength.lean))
- `Schubert.FinPermutation.applyRightAdjacentWord.length_descending` ([SchubertSandwich/FlagVarieties/TypeA/Permutations/AdjacentWordLength.lean](../SchubertSandwich/FlagVarieties/TypeA/Permutations/AdjacentWordLength.lean))
- `Schubert.FinPermutation.strongBruhatLT_irrefl` ([SchubertSandwich/FlagVarieties/TypeA/Permutations/BruhatCovers.lean](../SchubertSandwich/FlagVarieties/TypeA/Permutations/BruhatCovers.lean))
- `Schubert.FinPermutation.strongBruhatLT_trans` ([SchubertSandwich/FlagVarieties/TypeA/Permutations/BruhatCovers.lean](../SchubertSandwich/FlagVarieties/TypeA/Permutations/BruhatCovers.lean))
- `RationalRotations.exists_polar_bruhat` ([SchubertSandwich/RationalRotations/PolarCoordinates.lean](../SchubertSandwich/RationalRotations/PolarCoordinates.lean))
- `SchubertIntersections.coe_cellFrame` ([SchubertSandwich/SchubertIntersections/CellFrames.lean](../SchubertSandwich/SchubertIntersections/CellFrames.lean))
- `SchubertIntersections.matrixFlag_cellFrame` ([SchubertSandwich/SchubertIntersections/CellFrames.lean](../SchubertSandwich/SchubertIntersections/CellFrames.lean))
- `SchubertIntersections.isClosed_rankBoundSet` ([SchubertSandwich/SchubertIntersections/RankBounds.lean](../SchubertSandwich/SchubertIntersections/RankBounds.lean))
- `SchubertIntersections.eq_of_cellFlag_eq` ([SchubertSandwich/SchubertIntersections/RankInvariants.lean](../SchubertSandwich/SchubertIntersections/RankInvariants.lean))
- `CompactIncidence.coe_diskRotationUnit` ([SchubertSandwich/CompactIncidence/BruhatFactorization.lean](../SchubertSandwich/CompactIncidence/BruhatFactorization.lean))
- `CompactIncidence.diskWord_zero` ([SchubertSandwich/CompactIncidence/DiskWord.lean](../SchubertSandwich/CompactIncidence/DiskWord.lean))
- `CompactIncidence.coe_diskWordUnit` ([SchubertSandwich/CompactIncidence/DiskWord.lean](../SchubertSandwich/CompactIncidence/DiskWord.lean))

### Springer's multiplication rule (Section 3.1)

Status: **formalized**

Cited in the paper and proved here, by moving the middle upper triangular factor past $P\_{s\_j}$, which leaves one elementary matrix, and checking that conjugation by $P\_\tau$ keeps it upper triangular when $\ell(\tau s\_j)=\ell(\tau)+1$.

- `CompactIncidence.springerMultiplication_spec` ([SchubertSandwich/CompactIncidence/SpringerSpec.lean](../SchubertSandwich/CompactIncidence/SpringerSpec.lean))
- `SchubertIntersections.springer_mul_length` ([SchubertSandwich/FlagVarieties/Schubert/SpringerCells.lean](../SchubertSandwich/FlagVarieties/Schubert/SpringerCells.lean))
- `SchubertIntersections.springer_mul_ascent` ([SchubertSandwich/FlagVarieties/Schubert/SpringerCells.lean](../SchubertSandwich/FlagVarieties/Schubert/SpringerCells.lean))
- `CompactIncidence.diskRotation_mem_borelDoubleCell` ([SchubertSandwich/CompactIncidence/BruhatFactorization.lean](../SchubertSandwich/CompactIncidence/BruhatFactorization.lean))
- `SchubertIntersections.borelBruhatParameter_affine` ([SchubertSandwich/FlagVarieties/Schubert/BorelAbsorption.lean](../SchubertSandwich/FlagVarieties/Schubert/BorelAbsorption.lean))
- `SchubertIntersections.borelBruhatParameter` ([SchubertSandwich/FlagVarieties/Schubert/BorelAbsorption.lean](../SchubertSandwich/FlagVarieties/Schubert/BorelAbsorption.lean))

### Lemma 3.7 (`lem:incidence-par`)

Status: **formalized**

- `CompactIncidence.incidencePar_spec` ([SchubertSandwich/CompactIncidence/IncidenceSpace.lean](../SchubertSandwich/CompactIncidence/IncidenceSpace.lean))
- `CompactIncidence.incidencePar_surjective` ([SchubertSandwich/CompactIncidence/IncidenceSpace.lean](../SchubertSandwich/CompactIncidence/IncidenceSpace.lean))
- `CompactIncidence.incidencePar_injOn_interior` ([SchubertSandwich/CompactIncidence/IncidenceSpace.lean](../SchubertSandwich/CompactIncidence/IncidenceSpace.lean))

### The Schubert evaluation map (Section 3.1)

Status: **formalized**

- `CompactIncidence.evSchub_composition_spec` ([SchubertSandwich/CompactIncidence/PolarStatementForms.lean](../SchubertSandwich/CompactIncidence/PolarStatementForms.lean))
- `CompactIncidence.evSchub` ([SchubertSandwich/CompactIncidence/IncidenceSpace.lean](../SchubertSandwich/CompactIncidence/IncidenceSpace.lean))

### Lemma 3.8 (`lem:compact`)

Status: **formalized**

Here smoothness up to the boundary means that $\mathrm{ev}\_{\mathrm{Schub}}$ is the restriction of a smooth map on $\mathbb R^d$ with period one in each angle. The differential at a point of the fiber over $(U\_2,U\_3)$ is taken in the coordinates $(V\_2,V\_3)\mapsto(\mathrm{Im}\_{\mathrm{herm}}(V\_2U\_2^{-1}),\mathrm{Im}\_{\mathrm{herm}}(V\_3U\_3^{-1}))$ near $(U\_2,U\_3)$.

- `CompactIncidence.compactEvaluation_spec` ([SchubertSandwich/CompactIncidence/PolarEvaluationFibers.lean](../SchubertSandwich/CompactIncidence/PolarEvaluationFibers.lean))
- `CompactIncidence.evSchubFiber` ([SchubertSandwich/CompactIncidence/PolarEvaluationFibers.lean](../SchubertSandwich/CompactIncidence/PolarEvaluationFibers.lean))
- `CompactIncidence.evSchubFiberEquiv` ([SchubertSandwich/CompactIncidence/PolarEvaluationFibers.lean](../SchubertSandwich/CompactIncidence/PolarEvaluationFibers.lean))
- `CompactIncidence.evSchub_fiber_ae` ([SchubertSandwich/CompactIncidence/PolarEvaluationFibers.lean](../SchubertSandwich/CompactIncidence/PolarEvaluationFibers.lean))

### Boundary faces and critical values (Section 3.1)

Status: **formalized**

- `CompactIncidence.evSchubBoundaryCritical_spec` ([SchubertSandwich/CompactIncidence/PolarStatementForms.lean](../SchubertSandwich/CompactIncidence/PolarStatementForms.lean))
- `CompactIncidence.measure_evSchub_boundary` ([SchubertSandwich/CompactIncidence/PolarEvaluationFibers.lean](../SchubertSandwich/CompactIncidence/PolarEvaluationFibers.lean))
- `CompactIncidence.measure_schubertUnitaryCriticalValues` ([SchubertSandwich/CompactIncidence/UnitaryRegularity.lean](../SchubertSandwich/CompactIncidence/UnitaryRegularity.lean))

### Hermitian coordinates (Section 3.2)

Status: **formalized**

- `CompactIncidence.hermitianCoordinates_spec` ([SchubertSandwich/CompactIncidence/PolarStatementForms.lean](../SchubertSandwich/CompactIncidence/PolarStatementForms.lean))
- `CompactIncidence.hermitianCoordinateNumber` ([SchubertSandwich/CompactIncidence/HermitianIndex.lean](../SchubertSandwich/CompactIncidence/HermitianIndex.lean))
- `CompactIncidence.hermitianIndexEquiv` ([SchubertSandwich/CompactIncidence/HermitianIndex.lean](../SchubertSandwich/CompactIncidence/HermitianIndex.lean))
- `CompactIncidence.targetIndexEquiv_val` ([SchubertSandwich/CompactIncidence/TargetCoordinates.lean](../SchubertSandwich/CompactIncidence/TargetCoordinates.lean))
- `CompactIncidence.imaginaryHermitian_isHermitian` ([SchubertSandwich/CompactIncidence/TargetCoordinates.lean](../SchubertSandwich/CompactIncidence/TargetCoordinates.lean))

### Equation (3.9) (`eq:target-map`)

Status: **formalized**

- `CompactIncidence.evImDistISq_spec` ([SchubertSandwich/CompactIncidence/PolarStatementForms.lean](../SchubertSandwich/CompactIncidence/PolarStatementForms.lean))
- `CompactIncidence.evIm` ([SchubertSandwich/CompactIncidence/EvaluationCoordinates.lean](../SchubertSandwich/CompactIncidence/EvaluationCoordinates.lean))
- `CompactIncidence.distISq` ([SchubertSandwich/CompactIncidence/EvaluationCoordinates.lean](../SchubertSandwich/CompactIncidence/EvaluationCoordinates.lean))
- `CompactIncidence.evIm_wrap` ([SchubertSandwich/CompactIncidence/EvaluationCoordinates.lean](../SchubertSandwich/CompactIncidence/EvaluationCoordinates.lean))
- `CompactIncidence.distISq_wrap` ([SchubertSandwich/CompactIncidence/EvaluationCoordinates.lean](../SchubertSandwich/CompactIncidence/EvaluationCoordinates.lean))

### Equation (3.10) (`eq:hermitian-inverse`)

Status: **formalized**

- `CompactIncidence.hermitianInverse_spec` ([SchubertSandwich/CompactIncidence/OperatorBranch.lean](../SchubertSandwich/CompactIncidence/OperatorBranch.lean))
- `CompactIncidence.positiveBranch_analyticAt_opNorm_lt` ([SchubertSandwich/CompactIncidence/OperatorBranch.lean](../SchubertSandwich/CompactIncidence/OperatorBranch.lean))
- `CompactIncidence.positiveRoot_sq_of_operator_norm_lt` ([SchubertSandwich/CompactIncidence/OperatorBranch.lean](../SchubertSandwich/CompactIncidence/OperatorBranch.lean))
- `CompactIncidence.imaginaryHermitian_opNorm_lt_of_posDef` ([SchubertSandwich/CompactIncidence/OperatorBranch.lean](../SchubertSandwich/CompactIncidence/OperatorBranch.lean))

### Equation (3.11) (`eq:target-box`)

Status: **formalized**

- `CompactIncidence.targetBox_spec` ([SchubertSandwich/CompactIncidence/TargetCoordinatesSpec.lean](../SchubertSandwich/CompactIncidence/TargetCoordinatesSpec.lean))

### Lemma 3.12 (`lem:branch-alternatives`)

Status: **formalized**

- `CompactIncidence.evIm_branch_alternatives` ([SchubertSandwich/CompactIncidence/EvaluationCoordinates.lean](../SchubertSandwich/CompactIncidence/EvaluationCoordinates.lean))
- `CompactIncidence.unitary_pair_positive_distance` ([SchubertSandwich/CompactIncidence/BranchSeparation.lean](../SchubertSandwich/CompactIncidence/BranchSeparation.lean))
- `CompactIncidence.unitary_pair_wrong_distance` ([SchubertSandwich/CompactIncidence/BranchSeparation.lean](../SchubertSandwich/CompactIncidence/BranchSeparation.lean))

### Equation (3.13) (`eq:hermitian-pair-bound`)

Status: **formalized**

- `CompactIncidence.targetBox_hermitianPair_bound` ([SchubertSandwich/CompactIncidence/BranchSeparation.lean](../SchubertSandwich/CompactIncidence/BranchSeparation.lean))
- `CompactIncidence.targetHermitian_norm_sq_le` ([SchubertSandwich/CompactIncidence/TargetNorms.lean](../SchubertSandwich/CompactIncidence/TargetNorms.lean))
- `CompactIncidence.norm_le_targetBox_radius_add_infDist` ([SchubertSandwich/CompactIncidence/TargetBox.lean](../SchubertSandwich/CompactIncidence/TargetBox.lean))

### Equation (3.14) (`eq:eigenvector-contribution`)

Status: **formalized**

- `CompactIncidence.eigenvectorContribution_spec` ([SchubertSandwich/CompactIncidence/UnitaryBranchSpectrum.lean](../SchubertSandwich/CompactIncidence/UnitaryBranchSpectrum.lean))
- `CompactIncidence.unitaryBranchSpectrum_spec` ([SchubertSandwich/CompactIncidence/UnitaryBranchSpectrum.lean](../SchubertSandwich/CompactIncidence/UnitaryBranchSpectrum.lean))
- `CompactIncidence.commutingHermitian_common_basis` ([SchubertSandwich/CompactIncidence/UnitaryBranchSpectrum.lean](../SchubertSandwich/CompactIncidence/UnitaryBranchSpectrum.lean))

### Corollary 3.15 (`cor:real-fiber-count`)

Status: **formalized**

- `CompactIncidence.evIm_genericFiberCount_spec` ([SchubertSandwich/CompactIncidence/RealEvaluationFibers.lean](../SchubertSandwich/CompactIncidence/RealEvaluationFibers.lean))
- `CompactIncidence.evIm_fiber_ae_card` ([SchubertSandwich/CompactIncidence/RealEvaluationFibers.lean](../SchubertSandwich/CompactIncidence/RealEvaluationFibers.lean))
- `CompactIncidence.positiveUnitaryChart_haarDensity` ([SchubertSandwich/CompactIncidence/UnitaryChartHaarDensity.lean](../SchubertSandwich/CompactIncidence/UnitaryChartHaarDensity.lean))
- `CompactIncidence.ae_positiveUnitaryChart_of_density` ([SchubertSandwich/CompactIncidence/UnitaryChartHaarDensity.lean](../SchubertSandwich/CompactIncidence/UnitaryChartHaarDensity.lean))
- `CompactIncidence.schubertLiftedDistanceFiberEquiv` ([SchubertSandwich/CompactIncidence/RealEvaluationFibers.lean](../SchubertSandwich/CompactIncidence/RealEvaluationFibers.lean))

### Derivative conventions (Section 3.3)

Status: **formalized**

- `CompactIncidence.schubertJets_add_integer_angles` ([SchubertSandwich/CompactIncidence/SchubertJetPeriodicity.lean](../SchubertSandwich/CompactIncidence/SchubertJetPeriodicity.lean))
- `CompactIncidence.contDiff_schubertIncidence` ([SchubertSandwich/CompactIncidence/SchubertMap.lean](../SchubertSandwich/CompactIncidence/SchubertMap.lean))

### Lemma 3.16 (`lem:bounds`)

Status: **formalized**

Stated at every point of $\mathbb R^d$, with the radii in $\mathbb R$ and the angles through real representatives.

- `CompactIncidence.compactDerivativeBounds_spec` ([SchubertSandwich/CompactIncidence/PolarStatementForms.lean](../SchubertSandwich/CompactIncidence/PolarStatementForms.lean))
- `CompactIncidence.schubertEuclidean_common_bounds` ([SchubertSandwich/CompactIncidence/SchubertWBounds.lean](../SchubertSandwich/CompactIncidence/SchubertWBounds.lean))
- `CompactIncidence.norm_fderiv_schubertEucIncidence_le` ([SchubertSandwich/CompactIncidence/SchubertWBounds.lean](../SchubertSandwich/CompactIncidence/SchubertWBounds.lean))
- `CompactIncidence.norm_second_schubertEucIncidence_le` ([SchubertSandwich/CompactIncidence/SchubertWBounds.lean](../SchubertSandwich/CompactIncidence/SchubertWBounds.lean))

### Corollary 3.17 (`cor:max-norm-bounds`)

Status: **formalized**

Stated for all $\omega,\omega'\in\mathbb R^d$, the radii included.

- `Sandwich.analytic_bounds_global` ([SchubertSandwich/Paper/AnalyticBounds.lean](../SchubertSandwich/Paper/AnalyticBounds.lean))
- `Sandwich.analytic_bounds` ([SchubertSandwich/Paper/AnalyticBounds.lean](../SchubertSandwich/Paper/AnalyticBounds.lean))

### Dyadic points (Section 3.3)

Status: **formalized**

- `CompactIncidence.dyadicPolarPoint_spec` ([SchubertSandwich/CompactIncidence/PolarDyadicPoints.lean](../SchubertSandwich/CompactIncidence/PolarDyadicPoints.lean))
- `CompactIncidence.IsDyadicReal` ([SchubertSandwich/CompactIncidence/PolarDyadicPoints.lean](../SchubertSandwich/CompactIncidence/PolarDyadicPoints.lean))
- `CompactIncidence.IsDyadicPolarPoint` ([SchubertSandwich/CompactIncidence/PolarDyadicPoints.lean](../SchubertSandwich/CompactIncidence/PolarDyadicPoints.lean))

### Lemma 3.18 (`lem:dyadic-evaluation`)

Status: **formalized**

Here the approximations are computed by polynomial-time functions of the triple, the exponent $e$ and the accuracy $a$ in unary, and the integer numerators of the dyadic point $p/2^e$.

- `Sandwich.dyadicEvaluation_spec` ([SchubertSandwich/Paper/EffectiveAnalyticBounds.lean](../SchubertSandwich/Paper/EffectiveAnalyticBounds.lean))
- `Sandwich.dyadicJetErrors` ([SchubertSandwich/Paper/EffectiveAnalyticBounds.lean](../SchubertSandwich/Paper/EffectiveAnalyticBounds.lean))
- `Sandwich.dyadicJetErrorArrays` ([SchubertSandwich/Paper/EffectiveAnalyticBounds.lean](../SchubertSandwich/Paper/EffectiveAnalyticBounds.lean))
- `Sandwich.DyadicJetErrorArrays.TensorBounds` ([SchubertSandwich/Paper/EffectiveAnalyticBounds.lean](../SchubertSandwich/Paper/EffectiveAnalyticBounds.lean))
- `Sandwich.DyadicJetErrorArrays.OperatorBounds` ([SchubertSandwich/Paper/EffectiveAnalyticBounds.lean](../SchubertSandwich/Paper/EffectiveAnalyticBounds.lean))
- `Sandwich.dyadicEvaluationCode_finite_length_le` ([SchubertSandwich/Paper/DyadicEvaluationLengths.lean](../SchubertSandwich/Paper/DyadicEvaluationLengths.lean))
- `CompactIncidence.euclidean_tensor_contract` ([SchubertSandwich/CompactIncidence/EuclideanTensorBounds.lean](../SchubertSandwich/CompactIncidence/EuclideanTensorBounds.lean))
- `CompactIncidence.euclidean_tensor_contract₂` ([SchubertSandwich/CompactIncidence/EuclideanTensorBounds.lean](../SchubertSandwich/CompactIncidence/EuclideanTensorBounds.lean))

### Sine and cosine to b bits (Section 3.3)

Status: **formalized**

Cited in the paper and proved here, with $\pi$ from Machin's formula and sine and cosine from truncated Taylor series followed by four angle doublings.

- `DyadicEvaluation.angularJetWords_spec` ([SchubertSandwich/DyadicEvaluation/Rotations/AngularFP.lean](../SchubertSandwich/DyadicEvaluation/Rotations/AngularFP.lean))
- `DyadicEvaluation.angularJetWords_error` ([SchubertSandwich/DyadicEvaluation/Rotations/AngularFP.lean](../SchubertSandwich/DyadicEvaluation/Rotations/AngularFP.lean))
- `DyadicEvaluation.angularJetWords_mem_FP` ([SchubertSandwich/DyadicEvaluation/Rotations/AngularFP.lean](../SchubertSandwich/DyadicEvaluation/Rotations/AngularFP.lean))
- `DyadicEvaluation.angularCosJet_error` ([SchubertSandwich/DyadicEvaluation/Rotations/AngularJets.lean](../SchubertSandwich/DyadicEvaluation/Rotations/AngularJets.lean))
- `DyadicEvaluation.angularSinJet_error` ([SchubertSandwich/DyadicEvaluation/Rotations/AngularJets.lean](../SchubertSandwich/DyadicEvaluation/Rotations/AngularJets.lean))

### Lemma 3.19 (`lem:cap`)

Status: **formalized**

The expansion in the proof uses the generic counts $c^w\_{x,y}$ as structure constants and Monk's rule in the form proved for them, which gives $c^w\_{u,v}\le\binom n2^{\ell(u)}$.

- `Sandwich.coefficientCap_spec` ([SchubertSandwich/Paper/CoefficientCap.lean](../SchubertSandwich/Paper/CoefficientCap.lean))
- `Sandwich.coefficient_cap` ([SchubertSandwich/Paper/CoefficientCap.lean](../SchubertSandwich/Paper/CoefficientCap.lean))
- `Sandwich.coefficientCap_size_le` ([SchubertSandwich/Paper/CoefficientCap.lean](../SchubertSandwich/Paper/CoefficientCap.lean))
- `Sandwich.coefficientCap_wordFn` ([SchubertSandwich/Paper/ParameterFP.lean](../SchubertSandwich/Paper/ParameterFP.lean))
- `SchubertIntersections.schubertCoefficient_le_monkPath_bound` ([SchubertSandwich/SchubertIntersections/MonkPathBounds.lean](../SchubertSandwich/SchubertIntersections/MonkPathBounds.lean))
- `SchubertIntersections.monkChainCount_expansion` ([SchubertSandwich/SchubertIntersections/MonkPathExpansion.lean](../SchubertSandwich/SchubertIntersections/MonkPathExpansion.lean))
- `SchubertIntersections.monkChainCount_snoc` ([SchubertSandwich/SchubertIntersections/MonkPathExpansion.lean](../SchubertSandwich/SchubertIntersections/MonkPathExpansion.lean))
- `SchubertIntersections.one_le_monkChainCount_reduced` ([SchubertSandwich/SchubertIntersections/MonkPathBounds.lean](../SchubertSandwich/SchubertIntersections/MonkPathBounds.lean))
- `SchubertIntersections.monkChainCount_le_choose_pow` ([SchubertSandwich/SchubertIntersections/MonkPathBounds.lean](../SchubertSandwich/SchubertIntersections/MonkPathBounds.lean))
- `SchubertIntersections.monkChainCount` ([SchubertSandwich/SchubertIntersections/MonkPathExpansion.lean](../SchubertSandwich/SchubertIntersections/MonkPathExpansion.lean))
- `SchubertIntersections.schubertCoefficient_cutConvolution` ([SchubertSandwich/SchubertIntersections/MonkCutConvolution.lean](../SchubertSandwich/SchubertIntersections/MonkCutConvolution.lean))

### Cubes of the subdivision (Section 4.1)

Status: **formalized**

- `Sandwich.dyadicSubdivision_spec` ([SchubertSandwich/Paper/DyadicSubdivision.lean](../SchubertSandwich/Paper/DyadicSubdivision.lean))
- `Sandwich.cubesCertifiedAffineData_spec` ([SchubertSandwich/Paper/CertifiedCubes.lean](../SchubertSandwich/Paper/CertifiedCubes.lean))

### Equation (4.1) (`eq:source-mesh`)

Status: **formalized**

- `Sandwich.sourceMesh_spec` ([SchubertSandwich/Paper/MeshChoiceSpec.lean](../SchubertSandwich/Paper/MeshChoiceSpec.lean))

### Equation (4.2) (`eq:mesh-choice`)

Status: **formalized**

- `Sandwich.meshChoice_spec` ([SchubertSandwich/Paper/MeshChoiceSpec.lean](../SchubertSandwich/Paper/MeshChoiceSpec.lean))
- `Sandwich.targetMesh_eq_sourceCube` ([SchubertSandwich/Paper/PrecisionMeshes.lean](../SchubertSandwich/Paper/PrecisionMeshes.lean))
- `Sandwich.predicate_error_rational` ([SchubertSandwich/Paper/PrecisionMeshes.lean](../SchubertSandwich/Paper/PrecisionMeshes.lean))

### Lemma 4.3 (`lem:cube-affine-approximation`)

Status: **formalized**

- `Sandwich.cubeAffineApproximation_spec` ([SchubertSandwich/Paper/AffineApproximation.lean](../SchubertSandwich/Paper/AffineApproximation.lean))

### Equation (4.5) (`eq:conditioning`)

Status: **formalized**

- `Sandwich.conditioning_spec` ([SchubertSandwich/Paper/CubeGeometry.lean](../SchubertSandwich/Paper/CubeGeometry.lean))
- `LinearProgramming.inverseGram` ([SchubertSandwich/LinearProgramming/Matrix/Inverse.lean](../SchubertSandwich/LinearProgramming/Matrix/Inverse.lean))
- `LinearProgramming.safeInverseDen` ([SchubertSandwich/LinearProgramming/Matrix/InverseWords.lean](../SchubertSandwich/LinearProgramming/Matrix/InverseWords.lean))
- `LinearProgramming.inverseGram_prefixes_iff` ([SchubertSandwich/LinearProgramming/Matrix/Inverse.lean](../SchubertSandwich/LinearProgramming/Matrix/Inverse.lean))
- `LinearProgramming.safeInverseDen_pos` ([SchubertSandwich/LinearProgramming/Matrix/InverseWords.lean](../SchubertSandwich/LinearProgramming/Matrix/InverseWords.lean))

### Equation (4.6) (`eq:inverse-sets`)

Status: **formalized**

- `Sandwich.inverseSets_spec` ([SchubertSandwich/Paper/CubeGeometry.lean](../SchubertSandwich/Paper/CubeGeometry.lean))

### Lemma 4.7 (`lem:contraction`)

Status: **formalized**

- `Sandwich.dyadicCubeContraction_spec` ([SchubertSandwich/Paper/DyadicCubeGeometrySpec.lean](../SchubertSandwich/Paper/DyadicCubeGeometrySpec.lean))

### Equation (4.8) (`eq:affine-solution-error`)

Status: **formalized**

- `Sandwich.dyadicAffineSolutionError_spec` ([SchubertSandwich/Paper/DyadicCubeGeometrySpec.lean](../SchubertSandwich/Paper/DyadicCubeGeometrySpec.lean))

### Equation (4.9) (`eq:slab-normal`)

Status: **formalized**

- `Sandwich.slabNormalBound_spec` ([SchubertSandwich/Paper/SlabRowBound.lean](../SchubertSandwich/Paper/SlabRowBound.lean))
- `LinearProgramming.slabNormal_bad_row_bound` ([SchubertSandwich/LinearProgramming/Matrix/RowReductionBounds.lean](../SchubertSandwich/LinearProgramming/Matrix/RowReductionBounds.lean))

### The deterministic slab normal (Section 4.1)

Status: **formalized**

The first free variable is the first index $k$ whose row of $A=D\widehat{\mathrm{ev}}\_{\mathrm{Im},Q}$ lies in the span of the earlier rows. The singular-case row is the unique solution of $\nu^\top A=0$ with $\nu\_k=1$ and $\nu\_i=0$ for $i\gt k$, which is the solution given by reduced row echelon form.

- `Sandwich.slabNormal_spec` ([SchubertSandwich/Paper/SlabNormalSpec.lean](../SchubertSandwich/Paper/SlabNormalSpec.lean))
- `LinearProgramming.slabNormal` ([SchubertSandwich/LinearProgramming/Matrix/RowReductionNormal.lean](../SchubertSandwich/LinearProgramming/Matrix/RowReductionNormal.lean))
- `LinearProgramming.slabNormal_eq_num_div_scale` ([SchubertSandwich/LinearProgramming/Matrix/RowReductionNumerators.lean](../SchubertSandwich/LinearProgramming/Matrix/RowReductionNumerators.lean))
- `LinearProgramming.slabNormalNumerator_wordFn` ([SchubertSandwich/LinearProgramming/Matrix/RowReductionFP.lean](../SchubertSandwich/LinearProgramming/Matrix/RowReductionFP.lean))
- `LinearProgramming.slabNormalScale_wordFn` ([SchubertSandwich/LinearProgramming/Matrix/RowReductionScaleFP.lean](../SchubertSandwich/LinearProgramming/Matrix/RowReductionScaleFP.lean))
- `LinearProgramming.slabNormalScale_pos_of_ne_zero` ([SchubertSandwich/LinearProgramming/Matrix/RowReductionNumerators.lean](../SchubertSandwich/LinearProgramming/Matrix/RowReductionNumerators.lean))
- `LinearProgramming.slabNormalScale` ([SchubertSandwich/LinearProgramming/Matrix/RowReductionNormal.lean](../SchubertSandwich/LinearProgramming/Matrix/RowReductionNormal.lean))
- `LinearProgramming.safeInverseNum_abs_le` ([SchubertSandwich/LinearProgramming/Matrix/InverseWords.lean](../SchubertSandwich/LinearProgramming/Matrix/InverseWords.lean))
- `LinearProgramming.safeInverseNum` ([SchubertSandwich/LinearProgramming/Matrix/InverseWords.lean](../SchubertSandwich/LinearProgramming/Matrix/InverseWords.lean))

### Equation (4.10) (`eq:outer`)

Status: **formalized**

- `Sandwich.outerEnclosure_spec` ([SchubertSandwich/Paper/CubeGeometry.lean](../SchubertSandwich/Paper/CubeGeometry.lean))
- `Sandwich.cubeOuter` ([SchubertSandwich/Paper/CubePredicates.lean](../SchubertSandwich/Paper/CubePredicates.lean))
- `Sandwich.mem_cubeOuter_iff_of_good` ([SchubertSandwich/Paper/CubePredicates.lean](../SchubertSandwich/Paper/CubePredicates.lean))
- `Sandwich.mem_cubeOuter_iff_of_bad` ([SchubertSandwich/Paper/CubePredicates.lean](../SchubertSandwich/Paper/CubePredicates.lean))
- `CubeCovers.inverseBox` ([SchubertSandwich/CubeCovers/InverseBox.lean](../SchubertSandwich/CubeCovers/InverseBox.lean))
- `CubeCovers.slabBox` ([SchubertSandwich/CubeCovers/Slab.lean](../SchubertSandwich/CubeCovers/Slab.lean))
- `CubeCovers.inverseBox_mono_error` ([SchubertSandwich/CubeCovers/InverseBox.lean](../SchubertSandwich/CubeCovers/InverseBox.lean))
- `CubeCovers.rowOneNorm_ratCast` ([SchubertSandwich/CubeCovers/Slab.lean](../SchubertSandwich/CubeCovers/Slab.lean))
- `CubeCovers.rowOneNorm` ([SchubertSandwich/CubeCovers/Slab.lean](../SchubertSandwich/CubeCovers/Slab.lean))

### Outer sets enclose the image (Section 4.1)

Status: **formalized**

- `Sandwich.dyadicOuterMembership_spec` ([SchubertSandwich/Paper/OuterMembership.lean](../SchubertSandwich/Paper/OuterMembership.lean))
- `Sandwich.norm_dyadic_jacobian_le` ([SchubertSandwich/Paper/DyadicCubeContraction.lean](../SchubertSandwich/Paper/DyadicCubeContraction.lean))
- `Sandwich.outerMembership_spec` ([SchubertSandwich/Paper/OuterMembership.lean](../SchubertSandwich/Paper/OuterMembership.lean))
- `Sandwich.schubert_image_mem_dyadicCubeOuter` ([SchubertSandwich/Paper/DyadicCubeContraction.lean](../SchubertSandwich/Paper/DyadicCubeContraction.lean))
- `Sandwich.mem_cubeOuter_iff_integer` ([SchubertSandwich/Paper/IntegerCubePredicates.lean](../SchubertSandwich/Paper/IntegerCubePredicates.lean))
- `Sandwich.rawOuter_fpPred` ([SchubertSandwich/Paper/RawPredicateFP.lean](../SchubertSandwich/Paper/RawPredicateFP.lean))
- `Sandwich.rawSlabOuter_fpPred` ([SchubertSandwich/Paper/RawSlabFP.lean](../SchubertSandwich/Paper/RawSlabFP.lean))
- `Sandwich.rawInverseOuter_fpPred` ([SchubertSandwich/Paper/RawInverseFP.lean](../SchubertSandwich/Paper/RawInverseFP.lean))

### Retained cubes (Section 4.1)

Status: **formalized**

- `Sandwich.retainedCubes_spec` ([SchubertSandwich/Paper/RetainedCubes.lean](../SchubertSandwich/Paper/RetainedCubes.lean))

### Lemma 4.11 (`lem:cube-cutoff`)

Status: **formalized**

- `Sandwich.dyadicCubeCutoff_spec` ([SchubertSandwich/Paper/DyadicCubeGeometrySpec.lean](../SchubertSandwich/Paper/DyadicCubeGeometrySpec.lean))

### Equation (4.12) (`eq:cube-image-window`)

Status: **formalized**

- `Sandwich.dyadicCubeImageWindow_spec` ([SchubertSandwich/Paper/DyadicCubeGeometrySpec.lean](../SchubertSandwich/Paper/DyadicCubeGeometrySpec.lean))

### Equation (4.13) (`eq:witness-predicates`)

Status: **formalized**

- `Sandwich.dyadicWitnessPredicates_spec` ([SchubertSandwich/Paper/DyadicPointwise.lean](../SchubertSandwich/Paper/DyadicPointwise.lean))

### Lemma 4.14 (`lem:pointwise`)

Status: **formalized**

Here the triple, $p$ in unary, the cube indices, $j$ and the rational coordinates of $t$ are read from one bitstring. Inverses and the slab normal are computed exactly from leading and bordered minors of Gram matrices by fraction-free elimination.

- `Sandwich.pointwise_spec` ([SchubertSandwich/Paper/PointwiseSpec.lean](../SchubertSandwich/Paper/PointwiseSpec.lean))
- `Sandwich.dyadicPointwise` ([SchubertSandwich/Paper/DyadicPointwise.lean](../SchubertSandwich/Paper/DyadicPointwise.lean))
- `Sandwich.rationalWitness_fpPred` ([SchubertSandwich/Paper/RationalTargetWitness.lean](../SchubertSandwich/Paper/RationalTargetWitness.lean))
- `Sandwich.rationalLowerWitness_iff` ([SchubertSandwich/Paper/RationalTargetWitness.lean](../SchubertSandwich/Paper/RationalTargetWitness.lean))
- `Sandwich.rationalUpperWitness_iff` ([SchubertSandwich/Paper/RationalTargetWitness.lean](../SchubertSandwich/Paper/RationalTargetWitness.lean))
- `Sandwich.rationalTargetCode_length` ([SchubertSandwich/Paper/RationalTargetEncoding.lean](../SchubertSandwich/Paper/RationalTargetEncoding.lean))
- `Sandwich.rationalTargetCode_fraction` ([SchubertSandwich/Paper/RationalTargetEncoding.lean](../SchubertSandwich/Paper/RationalTargetEncoding.lean))
- `Sandwich.pointwise` ([SchubertSandwich/Paper/Pointwise.lean](../SchubertSandwich/Paper/Pointwise.lean))
- `CompactIncidence.targetBox_subset_countTargets_closure` ([SchubertSandwich/CompactIncidence/GenericCountTargets.lean](../SchubertSandwich/CompactIncidence/GenericCountTargets.lean))

### Seed and witness strings (Section 5.1)

Status: **formalized**

- `Sandwich.seedWitnessLengths_spec` ([SchubertSandwich/Paper/AlgorithmBounds.lean](../SchubertSandwich/Paper/AlgorithmBounds.lean))
- `Sandwich.targetIndexOfBits_bijective` ([SchubertSandwich/Paper/BitSampling.lean](../SchubertSandwich/Paper/BitSampling.lean))
- `Sandwich.targetBitsEquiv_apply` ([SchubertSandwich/Paper/BitSampling.lean](../SchubertSandwich/Paper/BitSampling.lean))
- `Sandwich.rawSeedLength_unary` ([SchubertSandwich/Paper/VerifierEncoding.lean](../SchubertSandwich/Paper/VerifierEncoding.lean))
- `Sandwich.rawWitnessLength_unary` ([SchubertSandwich/Paper/VerifierEncoding.lean](../SchubertSandwich/Paper/VerifierEncoding.lean))
- `Encodings.fixedFields_val` ([SchubertSandwich/Encodings/FixedFields.lean](../SchubertSandwich/Encodings/FixedFields.lean))
- `Encodings.fixedFields` ([SchubertSandwich/Encodings/FixedFields.lean](../SchubertSandwich/Encodings/FixedFields.lean))
- `Encodings.fixedFieldsBits_injective` ([SchubertSandwich/Encodings/FixedFields.lean](../SchubertSandwich/Encodings/FixedFields.lean))
- `Encodings.fixedFieldsBits` ([SchubertSandwich/Encodings/FixedFields.lean](../SchubertSandwich/Encodings/FixedFields.lean))
- `Encodings.fixedFieldsEquiv_apply` ([SchubertSandwich/Encodings/FixedFields.lean](../SchubertSandwich/Encodings/FixedFields.lean))
- `Encodings.fixedFieldsEquiv` ([SchubertSandwich/Encodings/FixedFields.lean](../SchubertSandwich/Encodings/FixedFields.lean))
- `Encodings.fixedFieldsEquiv_symm_apply` ([SchubertSandwich/Encodings/FixedFields.lean](../SchubertSandwich/Encodings/FixedFields.lean))
- `Encodings.fixedFieldsBits_fixedFields` ([SchubertSandwich/Encodings/FixedFields.lean](../SchubertSandwich/Encodings/FixedFields.lean))
- `Encodings.card_fixedFieldBits_predicate` ([SchubertSandwich/Encodings/FixedFields.lean](../SchubertSandwich/Encodings/FixedFields.lean))
- `Encodings.sum_fixedFieldBits` ([SchubertSandwich/Encodings/FixedFields.lean](../SchubertSandwich/Encodings/FixedFields.lean))

### Equation (5.1) (`eq:seed-center`)

Status: **formalized**

- `Sandwich.seedCenter_spec` ([SchubertSandwich/Paper/SamplingGrids.lean](../SchubertSandwich/Paper/SamplingGrids.lean))
- `Sandwich.rawTargetNumerator_fits` ([SchubertSandwich/Paper/RawTargetData.lean](../SchubertSandwich/Paper/RawTargetData.lean))
- `Sandwich.rawTargetNumerator` ([SchubertSandwich/Paper/RawTargetData.lean](../SchubertSandwich/Paper/RawTargetData.lean))

### Reduced expressions (Section 5.1)

Status: **formalized**

- `Sandwich.reducedExpressions_spec` ([SchubertSandwich/Paper/CanonicalWordEvaluation.lean](../SchubertSandwich/Paper/CanonicalWordEvaluation.lean))
- `Sandwich.canonicalReducedWord_query` ([SchubertSandwich/Paper/CanonicalWordEvaluation.lean](../SchubertSandwich/Paper/CanonicalWordEvaluation.lean))
- `Encodings.boundedSortingQuery_unary` ([SchubertSandwich/Encodings/BoundedSortingQuery.lean](../SchubertSandwich/Encodings/BoundedSortingQuery.lean))

### Lemma 5.2 (`lem:discrepancy-intervals`)

Status: **formalized**

- `Sandwich.discrepancyIntervals_spec` ([SchubertSandwich/Paper/DyadicSlabTableCorrect.lean](../SchubertSandwich/Paper/DyadicSlabTableCorrect.lean))

### Inequality (I1) (`eq:discrepancy-outer-slab`)

Status: **formalized**

- `Sandwich.discrepancyOuterSlab` ([SchubertSandwich/Paper/DiscrepancySlabSpecs.lean](../SchubertSandwich/Paper/DiscrepancySlabSpecs.lean))

### Inequalities (I2) (`eq:discrepancy-signed-rows`)

Status: **formalized**

- `Sandwich.discrepancySignedRows` ([SchubertSandwich/Paper/DiscrepancySlabSpecs.lean](../SchubertSandwich/Paper/DiscrepancySlabSpecs.lean))

### Inequality (I3) (`eq:discrepancy-largest-row`)

Status: **formalized**

- `Sandwich.discrepancyLargestRow` ([SchubertSandwich/Paper/DiscrepancySlabSpecs.lean](../SchubertSandwich/Paper/DiscrepancySlabSpecs.lean))

### Equation (5.3) (`eq:discrepancy-affine-inverse`)

Status: **formalized**

- `Sandwich.discrepancyAffineInverse` ([SchubertSandwich/Paper/DiscrepancySlabSpecs.lean](../SchubertSandwich/Paper/DiscrepancySlabSpecs.lean))

### Equation (5.4) (`eq:discrepancy-signed-row-bound`)

Status: **formalized**

- `Sandwich.discrepancySignedRowBound` ([SchubertSandwich/Paper/DiscrepancySlabSpecs.lean](../SchubertSandwich/Paper/DiscrepancySlabSpecs.lean))

### Short descriptions and the decoder (Section 5.1)

Status: **formalized**

Here the inequality is selected by a sign bit and a row index of $\lceil\log\_2 d\rceil$ bits, together $\lceil\log\_2(2d)\rceil$ bits, and the grid positions in each interval are counted from its least grid index in $\lbrace 0,\ldots,2^\ell-1\rbrace$.

- `Sandwich.decoderRange_spec` ([SchubertSandwich/Paper/DecoderRangeSpec.lean](../SchubertSandwich/Paper/DecoderRangeSpec.lean))
- `Sandwich.discrepancyDecoder_mem_FP` ([SchubertSandwich/Paper/CompressionCircuitFP.lean](../SchubertSandwich/Paper/CompressionCircuitFP.lean))
- `Sandwich.discrepancyDecoder_hits_wire` ([SchubertSandwich/Paper/CompressionRange.lean](../SchubertSandwich/Paper/CompressionRange.lean))
- `Sandwich.discrepancyDecoder` ([SchubertSandwich/Paper/CompressionDecoder.lean](../SchubertSandwich/Paper/CompressionDecoder.lean))
- `Sandwich.ValidShortSeed` ([SchubertSandwich/Paper/CompressionDecoder.lean](../SchubertSandwich/Paper/CompressionDecoder.lean))
- `Sandwich.decoderLastIndex_wordFn` ([SchubertSandwich/Paper/CompressionLastFP.lean](../SchubertSandwich/Paper/CompressionLastFP.lean))
- `Sandwich.discrepancyDecoder_lengths` ([SchubertSandwich/Paper/CompressionDecoder.lean](../SchubertSandwich/Paper/CompressionDecoder.lean))

### Lemma 5.5 (`lem:discrepancy-encoding`)

Status: **formalized**

- `Sandwich.discrepancyEncoding_spec` ([SchubertSandwich/Paper/DiscrepancyEncoding.lean](../SchubertSandwich/Paper/DiscrepancyEncoding.lean))
- `Sandwich.discrepancyParameters_power_bound` ([SchubertSandwich/Paper/DiscrepancyLengths.lean](../SchubertSandwich/Paper/DiscrepancyLengths.lean))
- `Sandwich.shortSeedBits_saving` ([SchubertSandwich/Paper/CompressionParameters.lean](../SchubertSandwich/Paper/CompressionParameters.lean))

### Equation (5.6) (`eq:description-length`)

Status: **formalized**

- `Sandwich.descriptionLength_spec` ([SchubertSandwich/Paper/MeshChoiceSpec.lean](../SchubertSandwich/Paper/MeshChoiceSpec.lean))
- `Sandwich.shortSeedBits` ([SchubertSandwich/Paper/CompressionParameters.lean](../SchubertSandwich/Paper/CompressionParameters.lean))
- `Sandwich.shortSeedBits_eq` ([SchubertSandwich/Paper/CompressionParameters.lean](../SchubertSandwich/Paper/CompressionParameters.lean))
- `Sandwich.descriptionOverhead` ([SchubertSandwich/Paper/Parameters.lean](../SchubertSandwich/Paper/Parameters.lean))

### The input encoding (Section 5.2)

Status: **formalized**

- `Sandwich.inputEncoding_spec` ([SchubertSandwich/Paper/PermutationCodes.lean](../SchubertSandwich/Paper/PermutationCodes.lean))
- `Sandwich.schubert` ([SchubertSandwich/Paper/SchubertInput.lean](../SchubertSandwich/Paper/SchubertInput.lean))
- `Encodings.paperTripleValid_iff` ([SchubertSandwich/Encodings/PermutationCodeValidation.lean](../SchubertSandwich/Encodings/PermutationCodeValidation.lean))
- `Encodings.paperTripleToInternal_mem_FP` ([SchubertSandwich/Encodings/PermutationCodeFP.lean](../SchubertSandwich/Encodings/PermutationCodeFP.lean))
- `Sandwich.schubert_of_translated` ([SchubertSandwich/Paper/SchubertInput.lean](../SchubertSandwich/Paper/SchubertInput.lean))
- `Sandwich.validInput_inputCode_ofFn` ([SchubertSandwich/Paper/PermutationCodes.lean](../SchubertSandwich/Paper/PermutationCodes.lean))
- `Sandwich.inputCode` ([SchubertSandwich/Paper/VerifierEncoding.lean](../SchubertSandwich/Paper/VerifierEncoding.lean))
- `Encodings.listOf_zero` ([SchubertSandwich/Encodings/Parse.lean](../SchubertSandwich/Encodings/Parse.lean))
- `Encodings.listOf` ([SchubertSandwich/Encodings/Parse.lean](../SchubertSandwich/Encodings/Parse.lean))

### The two predicates (Section 5.2)

Status: **formalized**

- `Sandwich.binaryPredicates_spec` ([SchubertSandwich/Paper/BinaryPredicates.lean](../SchubertSandwich/Paper/BinaryPredicates.lean))

### Equation (5.7) (`eq:binary-witness-tests`)

Status: **formalized**

- `Sandwich.binaryWitnessTests` ([SchubertSandwich/Paper/BinaryPredicates.lean](../SchubertSandwich/Paper/BinaryPredicates.lean))

### Degenerate inputs (Section 5.2)

Status: **formalized**

- `Sandwich.degenerateInputs_spec` ([SchubertSandwich/Paper/AlgorithmBounds.lean](../SchubertSandwich/Paper/AlgorithmBounds.lean))
- `Sandwich.raw_rank_one_exact` ([SchubertSandwich/Paper/RawBoundaryCounts.lean](../SchubertSandwich/Paper/RawBoundaryCounts.lean))
- `Sandwich.raw_rejection_exact` ([SchubertSandwich/Paper/RawBoundaryCounts.lean](../SchubertSandwich/Paper/RawBoundaryCounts.lean))
- `Sandwich.raw_reject_wrong_length` ([SchubertSandwich/Paper/RawBoundaryCounts.lean](../SchubertSandwich/Paper/RawBoundaryCounts.lean))
- `Sandwich.raw_reject_slot` ([SchubertSandwich/Paper/RawBoundaryCounts.lean](../SchubertSandwich/Paper/RawBoundaryCounts.lean))
- `RelativizedClasses.seedExtensions_card` ([SchubertSandwich/RelativizedClasses/SeedPadding.lean](../SchubertSandwich/RelativizedClasses/SeedPadding.lean))
- `RelativizedClasses.witnessCount_zeroPadding` ([SchubertSandwich/RelativizedClasses/Padding.lean](../SchubertSandwich/RelativizedClasses/Padding.lean))
- `LinearProgramming.flagOf_nil` ([SchubertSandwich/LinearProgramming/Input/Parse.lean](../SchubertSandwich/LinearProgramming/Input/Parse.lean))
- `LinearProgramming.flagOf` ([SchubertSandwich/LinearProgramming/Input/Parse.lean](../SchubertSandwich/LinearProgramming/Input/Parse.lean))

### Remark 5.8 (`rem:schubert-advice`)

Status: **formalized**

- `Sandwich.adviceCounting_spec` ([SchubertSandwich/Paper/CountingConsequences.lean](../SchubertSandwich/Paper/CountingConsequences.lean))
- `RelativizedClasses.mem_SharpPPoly_of_goodSeeds` ([SchubertSandwich/RelativizedClasses/Advice.lean](../SchubertSandwich/RelativizedClasses/Advice.lean))
- `RelativizedClasses.exists_common_seed` ([SchubertSandwich/RelativizedClasses/Advice.lean](../SchubertSandwich/RelativizedClasses/Advice.lean))

### The seed map (Section 5.3)

Status: **formalized**

- `Sandwich.seedMap_spec` ([SchubertSandwich/Paper/CompressionSpec.lean](../SchubertSandwich/Paper/CompressionSpec.lean))
- `Sandwich.seedMap` ([SchubertSandwich/Paper/CompressionDecoder.lean](../SchubertSandwich/Paper/CompressionDecoder.lean))
- `Sandwich.seedMap_circuit` ([SchubertSandwich/Paper/SeedMapCircuit.lean](../SchubertSandwich/Paper/SeedMapCircuit.lean))

### The doubling map (Section 5.3)

Status: **formalized**

- `RangeAvoidance.doublingMap_spec` ([SchubertSandwich/RangeAvoidance/DoublingSpec.lean](../SchubertSandwich/RangeAvoidance/DoublingSpec.lean))

### The failure record (Section 5.3)

Status: **formalized**

Cited in the paper from Chen, Hirahara, Li and Ren and proved here, for the doubling map of every polynomial-time family of maps $C:\lbrace 0,1\rbrace^m\to\lbrace 0,1\rbrace^{m+1}$ indexed by an input string.

- `RangeAvoidance.postorderFailure_spec` ([SchubertSandwich/RangeAvoidance/PostorderSpec.lean](../SchubertSandwich/RangeAvoidance/PostorderSpec.lean))
- `RangeAvoidance.uniformIteratedMap_pair` ([SchubertSandwich/RangeAvoidance/UniformSemantics.lean](../SchubertSandwich/RangeAvoidance/UniformSemantics.lean))
- `RangeAvoidance.pairTreeLeaf_enumerates` ([SchubertSandwich/RangeAvoidance/TreePairs.lean](../SchubertSandwich/RangeAvoidance/TreePairs.lean))
- `RangeAvoidance.FailureRecord.Valid.excludes` ([SchubertSandwich/RangeAvoidance/FailureRecord.lean](../SchubertSandwich/RangeAvoidance/FailureRecord.lean))
- `RangeAvoidance.existsUnique_encodedFailureRecord` ([SchubertSandwich/RangeAvoidance/UniformTreeCodec.lean](../SchubertSandwich/RangeAvoidance/UniformTreeCodec.lean))
- `RangeAvoidance.failureInvalidLanguage_mem_NP` ([SchubertSandwich/RangeAvoidance/UniformTreeNP.lean](../SchubertSandwich/RangeAvoidance/UniformTreeNP.lean))
- `RangeAvoidance.encodedFailureInvalid_iff_refutation` ([SchubertSandwich/RangeAvoidance/UniformTreeRefutation.lean](../SchubertSandwich/RangeAvoidance/UniformTreeRefutation.lean))
- `RangeAvoidance.failureCodeRefutes` ([SchubertSandwich/RangeAvoidance/UniformTreeRefutation.lean](../SchubertSandwich/RangeAvoidance/UniformTreeRefutation.lean))
- `RangeAvoidance.failureSubtreePosition` ([SchubertSandwich/RangeAvoidance/UniformTreeRecordSubtrees.lean](../SchubertSandwich/RangeAvoidance/UniformTreeRecordSubtrees.lean))
- `RangeAvoidance.failureSubtreeRoot` ([SchubertSandwich/RangeAvoidance/UniformTreeRecordSubtrees.lean](../SchubertSandwich/RangeAvoidance/UniformTreeRecordSubtrees.lean))
- `RangeAvoidance.iterateData_zero` ([SchubertSandwich/RangeAvoidance/Iteration.lean](../SchubertSandwich/RangeAvoidance/Iteration.lean))
- `RangeAvoidance.iterateData` ([SchubertSandwich/RangeAvoidance/Iteration.lean](../SchubertSandwich/RangeAvoidance/Iteration.lean))
- `RangeAvoidance.iterateData_state` ([SchubertSandwich/RangeAvoidance/Iteration.lean](../SchubertSandwich/RangeAvoidance/Iteration.lean))
- `RangeAvoidance.iteratedMap_length` ([SchubertSandwich/RangeAvoidance/Iteration.lean](../SchubertSandwich/RangeAvoidance/Iteration.lean))
- `RangeAvoidance.iteratedMap` ([SchubertSandwich/RangeAvoidance/Iteration.lean](../SchubertSandwich/RangeAvoidance/Iteration.lean))
- `RangeAvoidance.uniformIteratedMap_length` ([SchubertSandwich/RangeAvoidance/UniformIteration.lean](../SchubertSandwich/RangeAvoidance/UniformIteration.lean))
- `RangeAvoidance.uniformIteratedMap` ([SchubertSandwich/RangeAvoidance/UniformIteration.lean](../SchubertSandwich/RangeAvoidance/UniformIteration.lean))
- `RangeAvoidance.exists_unique_treeOutcome` ([SchubertSandwich/RangeAvoidance/TreeEvaluation.lean](../SchubertSandwich/RangeAvoidance/TreeEvaluation.lean))
- `RangeAvoidance.treeValid` ([SchubertSandwich/RangeAvoidance/TreeEvaluation.lean](../SchubertSandwich/RangeAvoidance/TreeEvaluation.lean))
- `RangeAvoidance.TreeFailure.toRecord_injective` ([SchubertSandwich/RangeAvoidance/FailureRecord.lean](../SchubertSandwich/RangeAvoidance/FailureRecord.lean))
- `RangeAvoidance.TreeFailure.toRecord` ([SchubertSandwich/RangeAvoidance/FailureRecord.lean](../SchubertSandwich/RangeAvoidance/FailureRecord.lean))
- `RangeAvoidance.failureRefutes_subtree_bounds` ([SchubertSandwich/RangeAvoidance/FailureRecordRefutations.lean](../SchubertSandwich/RangeAvoidance/FailureRecordRefutations.lean))
- `RangeAvoidance.failureRefutes` ([SchubertSandwich/RangeAvoidance/FailureRecordRefutations.lean](../SchubertSandwich/RangeAvoidance/FailureRecordRefutations.lean))
- `RangeAvoidance.failureRecordCode_injective` ([SchubertSandwich/RangeAvoidance/UniformTreeCodec.lean](../SchubertSandwich/RangeAvoidance/UniformTreeCodec.lean))
- `RangeAvoidance.failureRecordCode` ([SchubertSandwich/RangeAvoidance/UniformTreeRecord.lean](../SchubertSandwich/RangeAvoidance/UniformTreeRecord.lean))
- `RangeAvoidance.CanonicalFailureCode.decode_injective` ([SchubertSandwich/RangeAvoidance/UniformTreeCodec.lean](../SchubertSandwich/RangeAvoidance/UniformTreeCodec.lean))
- `RangeAvoidance.decodeFailureRecord` ([SchubertSandwich/RangeAvoidance/UniformTreeRecord.lean](../SchubertSandwich/RangeAvoidance/UniformTreeRecord.lean))
- `RangeAvoidance.word_eq_fpPred` ([SchubertSandwich/RangeAvoidance/UniformTransitionFP.lean](../SchubertSandwich/RangeAvoidance/UniformTransitionFP.lean))
- `RangeAvoidance.uniformTransition` ([SchubertSandwich/RangeAvoidance/UniformIteration.lean](../SchubertSandwich/RangeAvoidance/UniformIteration.lean))
- `RangeAvoidance.pairAddress_lt_iff` ([SchubertSandwich/RangeAvoidance/PostorderSpec.lean](../SchubertSandwich/RangeAvoidance/PostorderSpec.lean))

### The reverse walk (Section 5.3)

Status: **formalized**

- `RangeAvoidance.reverseWalk_spec` ([SchubertSandwich/RangeAvoidance/RecordSpecs.lean](../SchubertSandwich/RangeAvoidance/RecordSpecs.lean))
- `RangeAvoidance.encodedReverseInvalid_iff_refutation` ([SchubertSandwich/RangeAvoidance/RefutationCode.lean](../SchubertSandwich/RangeAvoidance/RefutationCode.lean))
- `RangeAvoidance.existsUnique_encodedCombinedRecord` ([SchubertSandwich/RangeAvoidance/UniformCombinedCode.lean](../SchubertSandwich/RangeAvoidance/UniformCombinedCode.lean))
- `RangeAvoidance.combinedRecordLength_eq` ([SchubertSandwich/RangeAvoidance/UniformCombinedFP.lean](../SchubertSandwich/RangeAvoidance/UniformCombinedFP.lean))
- `RangeAvoidance.combinedInvalidLanguage_mem_NP` ([SchubertSandwich/RangeAvoidance/UniformCombinedNP.lean](../SchubertSandwich/RangeAvoidance/UniformCombinedNP.lean))
- `RangeAvoidance.uniformOmittedOutput_mem_FP` ([SchubertSandwich/RangeAvoidance/UniformCombinedFP.lean](../SchubertSandwich/RangeAvoidance/UniformCombinedFP.lean))
- `RangeAvoidance.uniformOmittedOutput_pair_omitted` ([SchubertSandwich/RangeAvoidance/UniformCombinedFP.lean](../SchubertSandwich/RangeAvoidance/UniformCombinedFP.lean))
- `RangeAvoidance.existsUnique_combinedRecord` ([SchubertSandwich/RangeAvoidance/FailureRecordReverse.lean](../SchubertSandwich/RangeAvoidance/FailureRecordReverse.lean))
- `RangeAvoidance.CombinedRecord.Valid` ([SchubertSandwich/RangeAvoidance/FailureRecordReverse.lean](../SchubertSandwich/RangeAvoidance/FailureRecordReverse.lean))
- `RangeAvoidance.invalidCombinedRecord_iff_refutation` ([SchubertSandwich/RangeAvoidance/FailureRecordReverse.lean](../SchubertSandwich/RangeAvoidance/FailureRecordReverse.lean))
- `RangeAvoidance.combinedRefutes` ([SchubertSandwich/RangeAvoidance/FailureRecordReverse.lean](../SchubertSandwich/RangeAvoidance/FailureRecordReverse.lean))
- `RangeAvoidance.reverseRecord_length` ([SchubertSandwich/RangeAvoidance/ReverseWalk.lean](../SchubertSandwich/RangeAvoidance/ReverseWalk.lean))
- `RangeAvoidance.reverseRecord` ([SchubertSandwich/RangeAvoidance/ReverseWalk.lean](../SchubertSandwich/RangeAvoidance/ReverseWalk.lean))
- `RangeAvoidance.reverseWalkSpec_iff` ([SchubertSandwich/RangeAvoidance/ReverseWalkValidity.lean](../SchubertSandwich/RangeAvoidance/ReverseWalkValidity.lean))
- `RangeAvoidance.reverseRecordCode_length` ([SchubertSandwich/RangeAvoidance/UniformRecord.lean](../SchubertSandwich/RangeAvoidance/UniformRecord.lean))
- `RangeAvoidance.reverseRecordCode` ([SchubertSandwich/RangeAvoidance/UniformRecord.lean](../SchubertSandwich/RangeAvoidance/UniformRecord.lean))
- `RangeAvoidance.reverseRecordCode_injective` ([SchubertSandwich/RangeAvoidance/UniformRecord.lean](../SchubertSandwich/RangeAvoidance/UniformRecord.lean))
- `RangeAvoidance.reverseStateBits_length` ([SchubertSandwich/RangeAvoidance/UniformRecordFP.lean](../SchubertSandwich/RangeAvoidance/UniformRecordFP.lean))
- `RangeAvoidance.reverseStateBits` ([SchubertSandwich/RangeAvoidance/UniformRecordFP.lean](../SchubertSandwich/RangeAvoidance/UniformRecordFP.lean))
- `RangeAvoidance.EncodedReverseValid.omitted` ([SchubertSandwich/RangeAvoidance/RefutationCode.lean](../SchubertSandwich/RangeAvoidance/RefutationCode.lean))
- `RangeAvoidance.EncodedReverseValid` ([SchubertSandwich/RangeAvoidance/RefutationCode.lean](../SchubertSandwich/RangeAvoidance/RefutationCode.lean))
- `RangeAvoidance.reverseInvalidLanguage_mem_NP` ([SchubertSandwich/RangeAvoidance/UniformReverseNP.lean](../SchubertSandwich/RangeAvoidance/UniformReverseNP.lean))
- `RangeAvoidance.reverseInvalidLanguage` ([SchubertSandwich/RangeAvoidance/UniformReverseNP.lean](../SchubertSandwich/RangeAvoidance/UniformReverseNP.lean))
- `RangeAvoidance.validReverseRecord_omits_uniform` ([SchubertSandwich/RangeAvoidance/UniformSemantics.lean](../SchubertSandwich/RangeAvoidance/UniformSemantics.lean))
- `RangeAvoidance.ValidReverseRecord` ([SchubertSandwich/RangeAvoidance/Refutation.lean](../SchubertSandwich/RangeAvoidance/Refutation.lean))

### Equation (6.1) (`eq:conditional-exceptional`)

Status: **formalized**

- `Sandwich.polarExceptionalValues_min_spec` ([SchubertSandwich/Paper/ConditionalExceptionalMinimum.lean](../SchubertSandwich/Paper/ConditionalExceptionalMinimum.lean))
- `Sandwich.polarExceptionalValues_spec` ([SchubertSandwich/Paper/ConditionalTargetCharts.lean](../SchubertSandwich/Paper/ConditionalTargetCharts.lean))
- `ConditionalCounting.isCompact_exceptionalValues` ([SchubertSandwich/ConditionalCounting/ExceptionalValues.lean](../SchubertSandwich/ConditionalCounting/ExceptionalValues.lean))
- `Sandwich.conditionalExceptionalValues_spec` ([SchubertSandwich/Paper/ConditionalExceptionalSpec.lean](../SchubertSandwich/Paper/ConditionalExceptionalSpec.lean))
- `Sandwich.isCompact_conditionalRadialBoundary` ([SchubertSandwich/Paper/ConditionalGeometryExceptional.lean](../SchubertSandwich/Paper/ConditionalGeometryExceptional.lean))
- `ConditionalCounting.isCompact_nearSingular` ([SchubertSandwich/ConditionalCounting/NearSingular.lean](../SchubertSandwich/ConditionalCounting/NearSingular.lean))

### Lemma 6.2 (`lem:conditional-persistence`)

Status: **formalized**

- `Sandwich.evIm_regularFiber_count` ([SchubertSandwich/Paper/ConditionalRegularPersistence.lean](../SchubertSandwich/Paper/ConditionalRegularPersistence.lean))

### Lemma 6.3 (`lem:conditional-exact`)

Status: **formalized**

Here a dyadic number $a/2^e$ is given by the binary digits of $a$ and the exponent $e$ in unary, and the verifier is a polynomial-time language of pairs of the input and the witness string.

- `Sandwich.shiftedTargetExactCount_spec` ([SchubertSandwich/Paper/ConditionalShiftWitnessSpec.lean](../SchubertSandwich/Paper/ConditionalShiftWitnessSpec.lean))
- `Sandwich.shiftedTargetWitnessEquiv` ([SchubertSandwich/Paper/ConditionalShiftWitnessSpec.lean](../SchubertSandwich/Paper/ConditionalShiftWitnessSpec.lean))

### Equation (6.4) (`eq:conditional-shift-scale`)

Status: **formalized**

- `Sandwich.shiftedScale_spec` ([SchubertSandwich/Paper/ConditionalShiftScale.lean](../SchubertSandwich/Paper/ConditionalShiftScale.lean))
- `Sandwich.shiftedGridCount_spec` ([SchubertSandwich/Paper/ConditionalShiftScale.lean](../SchubertSandwich/Paper/ConditionalShiftScale.lean))
- `Sandwich.shiftedMeshExponent_spec` ([SchubertSandwich/Paper/ConditionalShiftScale.lean](../SchubertSandwich/Paper/ConditionalShiftScale.lean))
- `Sandwich.shiftedMesh_admissible` ([SchubertSandwich/Paper/ConditionalShiftScale.lean](../SchubertSandwich/Paper/ConditionalShiftScale.lean))

### Equation (6.5) (`eq:conditional-cube-enclosure`)

Status: **formalized**

- `Sandwich.shiftedCube_root_enclosure` ([SchubertSandwich/Paper/ConditionalShiftCertificates.lean](../SchubertSandwich/Paper/ConditionalShiftCertificates.lean))

### Zimand's circuit lower bound (Section 6.1)

Status: **formalized**

- `RelativizedClasses.ZimandCircuit` ([SchubertSandwich/RelativizedClasses/ZimandHardness.lean](../SchubertSandwich/RelativizedClasses/ZimandHardness.lean))
- `RelativizedClasses.ZimandCircuitReal` ([SchubertSandwich/RelativizedClasses/ZimandExponents.lean](../SchubertSandwich/RelativizedClasses/ZimandExponents.lean))
- `RelativizedClasses.CircuitIteration.circuitOrbit_pspaceComplete` ([SchubertSandwich/RelativizedClasses/CircuitIteration.lean](../SchubertSandwich/RelativizedClasses/CircuitIteration.lean))

### Lemma 6.6 (`lem:conditional-index`)

Status: **formalized**

Here the truth table is indexed by $0\le r\lt2^{\ell}$ with the $\ell$-bit big-endian expansion of $r$ as address, and the size of an oracle circuit counts its gates and the input wires of its membership gates.

- `Sandwich.conditionalTargetIndex` ([SchubertSandwich/Paper/ConditionalTargetIndex.lean](../SchubertSandwich/Paper/ConditionalTargetIndex.lean))
- `Sandwich.ConditionalTargetIndex` ([SchubertSandwich/Paper/ConditionalTargetIndex.lean](../SchubertSandwich/Paper/ConditionalTargetIndex.lean))
- `Sandwich.targetDecoderCircuit_spec` ([SchubertSandwich/Paper/ConditionalTableBit.lean](../SchubertSandwich/Paper/ConditionalTableBit.lean))
- `Sandwich.TargetDecoderCircuit` ([SchubertSandwich/Paper/ConditionalTargetSelection.lean](../SchubertSandwich/Paper/ConditionalTargetSelection.lean))
- `Sandwich.targetAddress` ([SchubertSandwich/Paper/ConditionalTargetSelection.lean](../SchubertSandwich/Paper/ConditionalTargetSelection.lean))

### Proposition 6.7 (`prop:conditional-selection`)

Status: **formalized**

- `Sandwich.conditionalTargetSelection` ([SchubertSandwich/Paper/ConditionalCountingTheorem.lean](../SchubertSandwich/Paper/ConditionalCountingTheorem.lean))
- `Sandwich.ConditionalTargetSelection` ([SchubertSandwich/Paper/ConditionalTargetSelection.lean](../SchubertSandwich/Paper/ConditionalTargetSelection.lean))
- `Sandwich.HasUniformRegularTargets` ([SchubertSandwich/Paper/ConditionalTargetSelection.lean](../SchubertSandwich/Paper/ConditionalTargetSelection.lean))

### Equation (6.8) (`eq:conditional-circuit-upper`)

Status: **formalized**

- `Sandwich.hardTarget_circuit_upper` ([SchubertSandwich/Paper/ConditionalHardTargetSeparation.lean](../SchubertSandwich/Paper/ConditionalHardTargetSeparation.lean))
- `Sandwich.ConditionalCircuitUpper` ([SchubertSandwich/Paper/ConditionalHardTargetSeparation.lean](../SchubertSandwich/Paper/ConditionalHardTargetSeparation.lean))

### Equation (6.9) (`eq:conditional-verifier-count`)

Status: **formalized**

Stated for every rank $n\ge2$ and every dyadic pair $(t,\tau)$ with $t\in B$, $0\lt\tau\le1$ and $t\notin\mathrm{ExcVal}\_\tau+\[-\tau,\tau\]^d$ for the given triple.

- `Sandwich.shiftedTargetVerifierCount_eq_schubert` ([SchubertSandwich/Paper/ConditionalTargetWitnessCount.lean](../SchubertSandwich/Paper/ConditionalTargetWitnessCount.lean))
- `Sandwich.shiftedTargetVerifierCount` ([SchubertSandwich/Paper/ConditionalTargetWitnessCount.lean](../SchubertSandwich/Paper/ConditionalTargetWitnessCount.lean))

### The parsimonious Cook–Levin theorem (Section 6.1)

Status: **formalized**

Cited in the paper and proved here, by the encoding of a circuit for the verifier with one variable per gate and a tautological clause for each witness bit the circuit does not read.

- `Permanents.parsimonious_cookLevin` ([SchubertSandwich/Permanents/CircuitCookLevinReduction.lean](../SchubertSandwich/Permanents/CircuitCookLevinReduction.lean))
- `Permanents.sharpP_parsimonious_circuitCNF` ([SchubertSandwich/Permanents/CircuitCookLevinReduction.lean](../SchubertSandwich/Permanents/CircuitCookLevinReduction.lean))

### Equation (6.10) (`eq:conditional-angle`)

Status: **formalized**

- `Sandwich.targetBoxAngle_coordinates` ([SchubertSandwich/Paper/ConditionalBox/ChartFormulas.lean](../SchubertSandwich/Paper/ConditionalBox/ChartFormulas.lean))

### Equation (6.11) (`eq:conditional-angle-phase`)

Status: **formalized**

- `Sandwich.targetBoxAngle_phase` ([SchubertSandwich/Paper/ConditionalBox/Angles.lean](../SchubertSandwich/Paper/ConditionalBox/Angles.lean))

### The box parametrization (Section 6.2)

Status: **formalized**

Here the coordinates of $\Omega\_{\mathrm{box}}$ are ordered with the $n(n-1)$ radii first, and the sign vector has an entry for every coordinate, of which only those of the angle parameters are used.

- `Sandwich.targetBoxParametrization_spec` ([SchubertSandwich/Paper/ConditionalBox/ChartFormulas.lean](../SchubertSandwich/Paper/ConditionalBox/ChartFormulas.lean))

### Choosing a box point and a normal (Section 6.2)

Status: **formalized**

- `Sandwich.targetBoxAdmissibleNormal_spec` ([SchubertSandwich/Paper/ConditionalBox/ChartSelection.lean](../SchubertSandwich/Paper/ConditionalBox/ChartSelection.lean))

### Equation (6.12) (`eq:normal`)

Status: **formalized**

- `Sandwich.TargetChart.AdmissibleNormal.box_full_norm` ([SchubertSandwich/Paper/ConditionalBox/BoxDerivativeRows.lean](../SchubertSandwich/Paper/ConditionalBox/BoxDerivativeRows.lean))

### Equation (6.13) (`eq:conditional-face-normal`)

Status: **formalized**

- `Sandwich.TargetChart.AdmissibleNormal.box_face_zero` ([SchubertSandwich/Paper/ConditionalBox/BoxDerivativeRows.lean](../SchubertSandwich/Paper/ConditionalBox/BoxDerivativeRows.lean))

### Admissible normals (Section 6.2)

Status: **formalized**

- `Sandwich.TargetChart.admissibleNormal_iff_boxRow` ([SchubertSandwich/Paper/ConditionalBox/ChartSlabRows.lean](../SchubertSandwich/Paper/ConditionalBox/ChartSlabRows.lean))

### Lemma 6.14 (`lem:box`)

Status: **formalized**

- `Sandwich.targetIntervalComponents` ([SchubertSandwich/Paper/ConditionalBox/BoxIntervalTheorem.lean](../SchubertSandwich/Paper/ConditionalBox/BoxIntervalTheorem.lean))
- `Sandwich.targetAdmissibleBoxComponents_spec` ([SchubertSandwich/Paper/ConditionalBox/BoxIntervalTheorem.lean](../SchubertSandwich/Paper/ConditionalBox/BoxIntervalTheorem.lean))

### Equation (6.17) (`eq:interval-coordinate`)

Status: **formalized**

- `Sandwich.targetInterval_coordinate` ([SchubertSandwich/Paper/ConditionalBox/SlabIntervals.lean](../SchubertSandwich/Paper/ConditionalBox/SlabIntervals.lean))

### Equation (6.18) (`eq:conditional-constraint-polynomial`)

Status: **formalized**

Here the slack coordinates are the rescaled $z\_m/s\_{\mathrm{slack}}$, so the polynomial is $\sum\_\ell h\_\ell^2+\sum\_m(g\_m-s\_{\mathrm{slack}}^2z\_m^2)^2$ and its zeros lie in $\[-1,1\]^N$.

- `Sandwich.boxSlabConstraintPolynomial_display` ([SchubertSandwich/Paper/ConditionalBox/SlabConstraintFormula.lean](../SchubertSandwich/Paper/ConditionalBox/SlabConstraintFormula.lean))

### Milnor's bound (Section 6.2)

Status: **formalized**

Cited in the paper and proved here for the number of connected components, the case of the bound used, by Milnor's argument with a generic height function on a compact perturbation.

- `RealAlgebraicSets.componentCount_le_milnor` ([SchubertSandwich/RealAlgebraicSets/Milnor.lean](../SchubertSandwich/RealAlgebraicSets/Milnor.lean))
- `RealAlgebraicSets.componentCount_le_of_degree` ([SchubertSandwich/RealAlgebraicSets/Milnor.lean](../SchubertSandwich/RealAlgebraicSets/Milnor.lean))
- `RealAlgebraicSets.iUnion_componentCount_le` ([SchubertSandwich/RealAlgebraicSets/ComponentUnions.lean](../SchubertSandwich/RealAlgebraicSets/ComponentUnions.lean))
- `RealAlgebraicSets.image_weakZeroSet_componentCount_le` ([SchubertSandwich/RealAlgebraicSets/ComponentUnions.lean](../SchubertSandwich/RealAlgebraicSets/ComponentUnions.lean))
- `RealAlgebraicSets.PolynomialSteps.equations_degree_le` ([SchubertSandwich/RealAlgebraicSets/PolynomialSteps.lean](../SchubertSandwich/RealAlgebraicSets/PolynomialSteps.lean))
- `RealAlgebraicSets.PolynomialSteps.valuation_mem_zeroSet` ([SchubertSandwich/RealAlgebraicSets/PolynomialSteps.lean](../SchubertSandwich/RealAlgebraicSets/PolynomialSteps.lean))
- `RealAlgebraicSets.PolynomialSteps.valuation_eq_of_mem_zeroSet` ([SchubertSandwich/RealAlgebraicSets/PolynomialSteps.lean](../SchubertSandwich/RealAlgebraicSets/PolynomialSteps.lean))

### The geodesic diameter theorem (Section 6.2)

Status: **formalized**

The proof uses the roadmap bound, which joins two points of a component lying in the unit ball of the zero set of a polynomial of degree $D$ in $N$ variables by a piecewise $C^1$ path of length at most $2^{(\max(2,D)\max(2,N))^{c}}$, instead of the geodesic-diameter bound $RD^{O(N)}$; for (6.18) both give $2^{\mathrm{poly}(n)}$.

- `RealAlgebraicSets.componentPathLength` ([SchubertSandwich/RealAlgebraicSets/RoadmapProof/Main.lean](../SchubertSandwich/RealAlgebraicSets/RoadmapProof/Main.lean))
- `RealAlgebraicSets.ComponentPathLength` ([SchubertSandwich/RealAlgebraicSets/RoadmapProof/Statement.lean](../SchubertSandwich/RealAlgebraicSets/RoadmapProof/Statement.lean))

### Equation (6.19) (`eq:conditional-path-differential`)

Status: **formalized**

- `Sandwich.targetSlab_path_differential` ([SchubertSandwich/Paper/ConditionalBox/PathEstimates.lean](../SchubertSandwich/Paper/ConditionalBox/PathEstimates.lean))

### Equation (6.20) (`eq:conditional-endpoint-estimate`)

Status: **formalized**

- `Sandwich.targetSlab_endpoint_estimate` ([SchubertSandwich/Paper/ConditionalBox/PathEstimates.lean](../SchubertSandwich/Paper/ConditionalBox/PathEstimates.lean))

### Equation (6.21) (`eq:conditional-component-length`)

Status: **formalized**

- `Sandwich.targetSlab_component_length` ([SchubertSandwich/Paper/ConditionalBox/ComponentLengthEstimates.lean](../SchubertSandwich/Paper/ConditionalBox/ComponentLengthEstimates.lean))

### Equation (6.22a) (`eq:conditional-spacing-box`)

Status: **formalized**

- `Sandwich.targetRadixPolynomial_spacingBox` ([SchubertSandwich/Paper/TargetPrefix/Precision.lean](../SchubertSandwich/Paper/TargetPrefix/Precision.lean))

### Equation (6.22b) (`eq:conditional-spacing-width`)

Status: **formalized**

- `Sandwich.targetRadixPolynomial_spacingWidth` ([SchubertSandwich/Paper/TargetPrefix/Precision.lean](../SchubertSandwich/Paper/TargetPrefix/Precision.lean))

### Equation (6.23) (`eq:target`)

Status: **formalized**

- `Sandwich.targetFromBits_binary` ([SchubertSandwich/Paper/ConditionalTargetDigits.lean](../SchubertSandwich/Paper/ConditionalTargetDigits.lean))
- `Sandwich.targetFromBits_spec` ([SchubertSandwich/Paper/ConditionalTargetDigits.lean](../SchubertSandwich/Paper/ConditionalTargetDigits.lean))

### The tolerance $\tau$ (Section 6.3)

Status: **formalized**

- `Sandwich.encodedTargetRadius_spec` ([SchubertSandwich/Paper/ConditionalTargetDigits.lean](../SchubertSandwich/Paper/ConditionalTargetDigits.lean))
- `Sandwich.encodedTargetRadius_binary` ([SchubertSandwich/Paper/ConditionalTargetDigits.lean](../SchubertSandwich/Paper/ConditionalTargetDigits.lean))

### Equation (6.24) (`eq:conditional-target-in-box`)

Status: **formalized**

- `Sandwich.encodedTargetInBox_spec` ([SchubertSandwich/Paper/ConditionalTargetDigits.lean](../SchubertSandwich/Paper/ConditionalTargetDigits.lean))
- `Sandwich.EncodedTargetInBox` ([SchubertSandwich/Paper/ConditionalTargetDigits.lean](../SchubertSandwich/Paper/ConditionalTargetDigits.lean))

### Choosing the domain, the normal and the bins (Section 6.3)

Status: **formalized**

- `Sandwich.targetAdmissibleChartWithBins` ([SchubertSandwich/Paper/TargetPrefix/SlabSelection.lean](../SchubertSandwich/Paper/TargetPrefix/SlabSelection.lean))

### Equation (6.25) (`eq:conditional-normal-intervals`)

Status: **formalized**

- `Sandwich.targetMagnitudeBin_binary` ([SchubertSandwich/Paper/TargetPrefix/SlabSelection.lean](../SchubertSandwich/Paper/TargetPrefix/SlabSelection.lean))
- `Sandwich.targetAdmissibleNormalBins_spec` ([SchubertSandwich/Paper/TargetPrefix/NormalBins.lean](../SchubertSandwich/Paper/TargetPrefix/NormalBins.lean))

### The pivot (Section 6.3)

Status: **formalized**

- `Sandwich.targetPivot_spec` ([SchubertSandwich/Paper/TargetPrefix/SlabSelection.lean](../SchubertSandwich/Paper/TargetPrefix/SlabSelection.lean))

### The prefix intervals and the component $C\_{\min}$ (Section 6.3)

Status: **formalized**

- `Sandwich.targetPrefixComponent_spec` ([SchubertSandwich/Paper/TargetPrefix/Pivot.lean](../SchubertSandwich/Paper/TargetPrefix/Pivot.lean))

### Equation (6.26) (`eq:conditional-prefix-intervals`)

Status: **formalized**

- `Sandwich.targetPrefixInterval_binary` ([SchubertSandwich/Paper/TargetPrefix/SlabSelection.lean](../SchubertSandwich/Paper/TargetPrefix/SlabSelection.lean))
- `Sandwich.targetAdmissiblePivotAndGap_spec` ([SchubertSandwich/Paper/TargetPrefix/Pivot.lean](../SchubertSandwich/Paper/TargetPrefix/Pivot.lean))

### Oracle machines and bit requests (Section 6.3)

Status: **formalized**

Here an oracle machine is a multitape Turing machine one of whose work tapes is the query tape, and a space bound limits every head position in every reachable configuration.

- `Sandwich.endpointOracleConventions` ([SchubertSandwich/Paper/ConditionalEndpointSpecification.lean](../SchubertSandwich/Paper/ConditionalEndpointSpecification.lean))
- `RelativizedClasses.NatOracleMachine.step_query` ([SchubertSandwich/RelativizedClasses/NatOracleMachine.lean](../SchubertSandwich/RelativizedClasses/NatOracleMachine.lean))
- `RelativizedClasses.NatOracleMachine.queryHead_le` ([SchubertSandwich/RelativizedClasses/NatOracleMachine.lean](../SchubertSandwich/RelativizedClasses/NatOracleMachine.lean))

### Lemma 6.27 (`lem:conditional-endpoint`)

Status: **formalized**

- `Sandwich.conditionalEndpointBit` ([SchubertSandwich/Paper/ConditionalEndpointBit.lean](../SchubertSandwich/Paper/ConditionalEndpointBit.lean))
- `Sandwich.EndpointBitSpecification` ([SchubertSandwich/Paper/ConditionalEndpointSpecification.lean](../SchubertSandwich/Paper/ConditionalEndpointSpecification.lean))
- `Sandwich.endpointPrefixOracle` ([SchubertSandwich/Paper/ConditionalEndpointSpecification.lean](../SchubertSandwich/Paper/ConditionalEndpointSpecification.lean))
- `Sandwich.encodeEndpointBit` ([SchubertSandwich/Paper/ConditionalEndpointSpecification.lean](../SchubertSandwich/Paper/ConditionalEndpointSpecification.lean))
- `Sandwich.indexedEndpointRoots` ([SchubertSandwich/Paper/ConditionalTargetIndexedRoots.lean](../SchubertSandwich/Paper/ConditionalTargetIndexedRoots.lean))
- `Sandwich.targetComponentEndpoint_root` ([SchubertSandwich/Paper/ConditionalTargetEndpoint.lean](../SchubertSandwich/Paper/ConditionalTargetEndpoint.lean))
- `Sandwich.conditionalEndpointRoot` ([SchubertSandwich/Paper/ConditionalEndpointRoot.lean](../SchubertSandwich/Paper/ConditionalEndpointRoot.lean))
- `Sandwich.endpointRealRoot_approximation` ([SchubertSandwich/Paper/ConditionalEndpointRoot.lean](../SchubertSandwich/Paper/ConditionalEndpointRoot.lean))

### Quadratic encoding of arithmetic (Section 6.3)

Status: **formalized**

Cited in the paper and proved here, by one new variable and one equation of degree at most two for each gate of a rational program, whose solutions correspond bijectively to the points where every denominator is positive.

- `Sandwich.TargetRationalProgram.quadraticEncoding` ([SchubertSandwich/Paper/ConditionalTargetLiftGates.lean](../SchubertSandwich/Paper/ConditionalTargetLiftGates.lean))
- `Sandwich.TargetRationalProgram.quadraticSolutionsEquiv` ([SchubertSandwich/Paper/ConditionalTargetLiftGates.lean](../SchubertSandwich/Paper/ConditionalTargetLiftGates.lean))

### Equation (6.27a) (`eq:conditional-midpoint-bit`)

Status: **formalized**

- `Sandwich.endpointMidpoint_spec` ([SchubertSandwich/Paper/ConditionalTargetPrefixBits.lean](../SchubertSandwich/Paper/ConditionalTargetPrefixBits.lean))
- `Sandwich.endpointMidpointNumerator_read` ([SchubertSandwich/Paper/ConditionalTargetPrefixBits.lean](../SchubertSandwich/Paper/ConditionalTargetPrefixBits.lean))
- `Sandwich.endpointMidpointNumerator_value` ([SchubertSandwich/Paper/ConditionalTargetPrefixBits.lean](../SchubertSandwich/Paper/ConditionalTargetPrefixBits.lean))
- `Sandwich.endpointMidpointQuery_eq` ([SchubertSandwich/Paper/ConditionalTargetPrefixBits.lean](../SchubertSandwich/Paper/ConditionalTargetPrefixBits.lean))

### Renegar's quantifier elimination (Section 6.3)

Status: **formalized**

Cited in the paper and proved here. The log-space-uniform circuit family is constructed directly, in place of the paper's route through the parallel random-access machine and the simulation of Greenlaw, Hoover and Ruzzo.

- `Schubert.renegarUniformQuantifierElimination` ([SchubertSandwich/AlgebraicAlgorithms/Renegar/UniformComplete.lean](../SchubertSandwich/AlgebraicAlgorithms/Renegar/UniformComplete.lean))
- `PolynomialSystems.renegarQuantifierElimination` ([SchubertSandwich/RealAlgebraicSets/Elimination/QuantitativeElimination.lean](../SchubertSandwich/RealAlgebraicSets/Elimination/QuantitativeElimination.lean))
- `Schubert.RenegarUniformQuantifierElimination` ([SchubertSandwich/AlgebraicAlgorithms/Renegar/Uniformity.lean](../SchubertSandwich/AlgebraicAlgorithms/Renegar/Uniformity.lean))
- `PolynomialSystems.RenegarQuantifierElimination` ([SchubertSandwich/PolynomialSystems/Renegar.lean](../SchubertSandwich/PolynomialSystems/Renegar.lean))
- `PolynomialSystems.RealQEShape.geometrySize` ([SchubertSandwich/PolynomialSystems/RenegarEncoding.lean](../SchubertSandwich/PolynomialSystems/RenegarEncoding.lean))

### Equation (6.27b) (`eq:conditional-elimination-bounds`)

Status: **formalized**

Stated with one exponent $a\_{\mathrm{Ren}}$ for all $n\ge2$, with the elimination circuit family that computes the output.

- `Sandwich.conditionalEliminationBounds` ([SchubertSandwich/Paper/ConditionalEndpointEliminationBounds.lean](../SchubertSandwich/Paper/ConditionalEndpointEliminationBounds.lean))

### Root approximation (Section 6.3)

Status: **formalized**

Cited in the paper and proved here, by Neff's splitting of the square-free part into factors with clustered roots, keeping one approximation for each distinct real root. The list is padded with zeros to length $D$; each approximation has $\mu+2$ binary fractional places. The theorem holds for every precision $\mu$: the separation bound between distinct roots is computed inside it from $D$ and $H$, so Lemma 6.27 uses $\mu=bdL+6$ in place of the paper's $\max\\{bdL+6,4D(D+H)\\}$, which serves only to meet the precondition (2.8) of the cited algorithm. The uniform circuits are built directly, in place of the citation of Yu and Ko.

- `RelativizedClasses.neffUniformRealRootApproximation` ([SchubertSandwich/AlgebraicAlgorithms/Neff/RealRoots/Indexed.lean](../SchubertSandwich/AlgebraicAlgorithms/Neff/RealRoots/Indexed.lean))
- `RelativizedClasses.NeffRealRootCircuit.resources` ([SchubertSandwich/AlgebraicAlgorithms/Neff/RealRoots/Indexed.lean](../SchubertSandwich/AlgebraicAlgorithms/Neff/RealRoots/Indexed.lean))
- `RelativizedClasses.RootApproximationData.neffRealNumerators_spec` ([SchubertSandwich/AlgebraicAlgorithms/Neff/RealRoots/Statement.lean](../SchubertSandwich/AlgebraicAlgorithms/Neff/RealRoots/Statement.lean))
- `RelativizedClasses.neffIndexedRealRootApproximation` ([SchubertSandwich/AlgebraicAlgorithms/Neff/RealRoots/Indexed.lean](../SchubertSandwich/AlgebraicAlgorithms/Neff/RealRoots/Indexed.lean))
- `RelativizedClasses.NeffIndexedRealRootApproximation` ([SchubertSandwich/AlgebraicAlgorithms/Neff/RealRoots/Statement.lean](../SchubertSandwich/AlgebraicAlgorithms/Neff/RealRoots/Statement.lean))

### Circuit evaluation in small space (Section 6.3)

Status: **formalized**

Cited in the paper and proved here, for log-space-uniform layered circuit families in a size parameter, in work space polynomial in the depth and the length of a gate address.

- `RelativizedClasses.borodinIndexedSimulation` ([SchubertSandwich/RelativizedClasses/IndexedReadout.lean](../SchubertSandwich/RelativizedClasses/IndexedReadout.lean))
- `RelativizedClasses.BorodinIndexedSimulation` ([SchubertSandwich/RelativizedClasses/IndexedParallel.lean](../SchubertSandwich/RelativizedClasses/IndexedParallel.lean))

### Equation (6.28) (`eq:conditional-block-length`)

Status: **formalized**

- `Sandwich.targetBlockLength_spec` ([SchubertSandwich/Paper/TargetPrefix/SlabSelection.lean](../SchubertSandwich/Paper/TargetPrefix/SlabSelection.lean))
- `Sandwich.targetAdmissiblePivotAndGap_spec` ([SchubertSandwich/Paper/TargetPrefix/Pivot.lean](../SchubertSandwich/Paper/TargetPrefix/Pivot.lean))
- `Sandwich.targetAdvanceLength` ([SchubertSandwich/Paper/ConditionalTargetDecoding.lean](../SchubertSandwich/Paper/ConditionalTargetDecoding.lean))

### Equation (6.29) (`eq:gap`)

Status: **formalized**

- `Sandwich.targetAdmissibleGapWidth_spec` ([SchubertSandwich/Paper/TargetPrefix/GapWidth.lean](../SchubertSandwich/Paper/TargetPrefix/GapWidth.lean))

### Lemma 6.30 (`lem:conditional-rounding`)

Status: **formalized**

- `Sandwich.conditionalRounding` ([SchubertSandwich/Paper/TargetPrefix/ComponentRounding.lean](../SchubertSandwich/Paper/TargetPrefix/ComponentRounding.lean))
- `Sandwich.DyadicBitRequest.roundedParity` ([SchubertSandwich/Paper/ConditionalTableRounding.lean](../SchubertSandwich/Paper/ConditionalTableRounding.lean))
- `Sandwich.targetDecodingRule_spec` ([SchubertSandwich/Paper/ConditionalTargetRounding.lean](../SchubertSandwich/Paper/ConditionalTargetRounding.lean))
- `Sandwich.TargetDecodingRule` ([SchubertSandwich/Paper/ConditionalTargetDecoding.lean](../SchubertSandwich/Paper/ConditionalTargetDecoding.lean))

### Lemma 6.32 (`lem:conditional-sequence-count`)

Status: **formalized**

- `Sandwich.conditionalSequenceCount` ([SchubertSandwich/Paper/ConditionalSequenceCount.lean](../SchubertSandwich/Paper/ConditionalSequenceCount.lean))
- `Sandwich.minimumScoreSeparation` ([SchubertSandwich/Paper/ConditionalSequenceCount.lean](../SchubertSandwich/Paper/ConditionalSequenceCount.lean))
- `Sandwich.minimumScoreSeparation_le_pair` ([SchubertSandwich/Paper/ConditionalSequenceCount.lean](../SchubertSandwich/Paper/ConditionalSequenceCount.lean))
- `Sandwich.targetNumberOfAdvances_spec` ([SchubertSandwich/Paper/ConditionalTargetShells.lean](../SchubertSandwich/Paper/ConditionalTargetShells.lean))
- `Sandwich.TargetNumberOfAdvances` ([SchubertSandwich/Paper/ConditionalTargetDecoding.lean](../SchubertSandwich/Paper/ConditionalTargetDecoding.lean))

### Lemma 6.34 (`lem:conditional-table-bit`)

Status: **formalized**

Here TableBit is a program on a state word of length $\mathrm{poly}(n+\log L)$ whose steps are computable in polynomial time; iterating the steps with a clock gives a Turing machine in $\mathrm{PSPACE}$, which is the form used in Lemma 6.6.

- `Sandwich.conditionalTableBit` ([SchubertSandwich/Paper/ConditionalTableBit.lean](../SchubertSandwich/Paper/ConditionalTableBit.lean))
- `Sandwich.TargetTableBit` ([SchubertSandwich/Paper/ConditionalTableBitSpecification.lean](../SchubertSandwich/Paper/ConditionalTableBitSpecification.lean))
- `Sandwich.tableProgram_recursion` ([SchubertSandwich/Paper/ConditionalTableRecursion.lean](../SchubertSandwich/Paper/ConditionalTableRecursion.lean))
- `Sandwich.targetStarts` ([SchubertSandwich/Paper/ConditionalTargetDecoding.lean](../SchubertSandwich/Paper/ConditionalTargetDecoding.lean))

### Proposition A.1 (`prop:conditional-selection-shnp`)

Status: **formalized**

The algorithm outputs the target of $f\_L$ with radius $\tau/4$, where $L=2^{D\lceil\log\_2 n\rceil}$. The bound on $|\mathcal B\_\tau|$ comes from Lemma 6.34, and the isolating prime of Buhrman, Fortnow and Laplante is proved here.

- `Sandwich.shnpTargetSelection` ([SchubertSandwich/Paper/ShnpTargetSelection.lean](../SchubertSandwich/Paper/ShnpTargetSelection.lean))
- `Sandwich.HasUniformRegularTargets` ([SchubertSandwich/Paper/ConditionalTargetSelection.lean](../SchubertSandwich/Paper/ConditionalTargetSelection.lean))
- `Sandwich.shnpSelect` ([SchubertSandwich/Paper/ShnpQuarterTarget.lean](../SchubertSandwich/Paper/ShnpQuarterTarget.lean))
- `Sandwich.shnpSelect_mem_FP` ([SchubertSandwich/Paper/ShnpQuarterTarget.lean](../SchubertSandwich/Paper/ShnpQuarterTarget.lean))
- `Sandwich.shnpSelect_spec` ([SchubertSandwich/Paper/ShnpQuarterTarget.lean](../SchubertSandwich/Paper/ShnpQuarterTarget.lean))
- `Sandwich.exists_nearExceptionalWords_card` ([SchubertSandwich/Paper/ShnpTableBitCount.lean](../SchubertSandwich/Paper/ShnpTableBitCount.lean))
- `Sandwich.RecordEvaluates.unique` ([SchubertSandwich/Paper/ShnpTableBitCount.lean](../SchubertSandwich/Paper/ShnpTableBitCount.lean))
- `StrongHardness.exists_isolating_prime` ([SchubertSandwich/StrongHardness/PrimeIsolation.lean](../SchubertSandwich/StrongHardness/PrimeIsolation.lean))
- `StrongHardness.exists_isolatingDecoder` ([SchubertSandwich/StrongHardness/IsolatingDecoder.lean](../SchubertSandwich/StrongHardness/IsolatingDecoder.lean))
- `StrongHardness.isolationQueryLanguage_mem_NP` ([SchubertSandwich/StrongHardness/IsolatingDecoderNP.lean](../SchubertSandwich/StrongHardness/IsolatingDecoderNP.lean))
- `StrongHardness.decoderAdvice_length` ([SchubertSandwich/StrongHardness/IsolatingDecoderQuery.lean](../SchubertSandwich/StrongHardness/IsolatingDecoderQuery.lean))
- `StrongHardness.decoderTime_le` ([SchubertSandwich/StrongHardness/IsolationBounds.lean](../SchubertSandwich/StrongHardness/IsolationBounds.lean))
- `StrongHardness.exists_adviceExponent` ([SchubertSandwich/StrongHardness/IsolationBounds.lean](../SchubertSandwich/StrongHardness/IsolationBounds.lean))

### Equation (A.2) (`eq:shnp-cover`)

Status: **formalized**

The certificate test works in the lifted cube $\[0,1\]^d$ and uses the global sup-norm bounds of Lemma 3.16, with $K=10^6d^3$ in place of $K\_0$, and the grid exponent $q=T+5d+24$, which gives $4(d+1)(K+1)\le2^{q-T}$. The value is compared exactly with $\tau/2$, and the least singular value test is decided exactly by Sylvester's criterion on an integer Gram matrix, whose leading principal minors come from fraction-free elimination.

- `Sandwich.exists_shnpCertifier` ([SchubertSandwich/Paper/ShnpCertifier.lean](../SchubertSandwich/Paper/ShnpCertifier.lean))
- `StrongHardness.CertifiedWord` ([SchubertSandwich/StrongHardness/CertifiedWords.lean](../SchubertSandwich/StrongHardness/CertifiedWords.lean))
- `Sandwich.ShnpPasses` ([SchubertSandwich/Paper/ShnpCertificateSound.lean](../SchubertSandwich/Paper/ShnpCertificateSound.lean))
- `Sandwich.shnpPasses_sound` ([SchubertSandwich/Paper/ShnpCertificateSound.lean](../SchubertSandwich/Paper/ShnpCertificateSound.lean))
- `Sandwich.shnpPasses_complete` ([SchubertSandwich/Paper/ShnpCertificateComplete.lean](../SchubertSandwich/Paper/ShnpCertificateComplete.lean))
- `LinearProgramming.posDef_iff_leadingMinor_pos` ([SchubertSandwich/LinearProgramming/Matrix/SylvesterCriterion.lean](../SchubertSandwich/LinearProgramming/Matrix/SylvesterCriterion.lean))
- `LinearProgramming.exists_unit_norm_le_iff_not_posDef` ([SchubertSandwich/LinearProgramming/Matrix/SylvesterCriterion.lean](../SchubertSandwich/LinearProgramming/Matrix/SylvesterCriterion.lean))
