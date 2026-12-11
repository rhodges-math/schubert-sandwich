# Lean verification of *A Schubert Sandwich: #P-Hardness and Conditional Completeness*

This repository, `rhodges-math/schubert-sandwich` (release 1.1.0), contains a
Lean 4 formalization of *A Schubert Sandwich: #P-Hardness and Conditional
Completeness* (Reuven Hodges and Hanzhang Yin, 2026), [arXiv:2612.11453](https://arxiv.org/abs/2612.11453).

All results of the paper are formalized. Let
$\mathrm{Schubert}(u,v;w)=c^w\_{u,v}$ be the type $A$ Schubert structure
constant of three permutations given in one-line notation. Given a $3$-CNF
formula $F$ and $s\ge1$ in unary, one can construct in polynomial time a
single-cycle Pieri input whose coefficient is congruent to $\\#\mathrm{SAT}(F)$
modulo $2^s$, so that $\\#\mathrm{SAT}$ has a polynomial-time metric reduction
to $\mathrm{Schubert}$ with one exact query (Theorem 1.1), and deciding whether
a coefficient is odd is $\oplus\mathrm{P}$-complete, already on single-cycle
Pieri inputs (Corollary 1.2). The zero-one permanent has a metric reduction to
$\mathrm{Schubert}$ with one query on a Monk input, on which
$\mathrm{Schubert}$ is $\\#\mathrm{P}$-complete (Theorem 1.3). Two predicates
computable in deterministic polynomial time on a common witness set have
counts that bound $c^w\_{u,v}$ for every seed, with expected difference at most
$2^{-s}$, so that $\mathrm{Schubert}$ is in $\mathrm{BP}\cdot\\#\mathrm{P}$
(Theorem 1.4) and in $\\#\mathrm{P}/\mathrm{poly}$ (Remark 5.8). It is in
$\\#\mathrm{P}^{\mathrm{NP}}$ with one NP query per nondeterministic branch
(Theorem 1.7), the threshold problem with polynomially bounded threshold is in
NP (Corollary 1.8), and under Zimand's circuit hardness hypothesis or Korten
and Santhanam's strong hardness hypothesis $\mathsf{SH}(\mathrm{NP},1)$,
$\mathrm{Schubert}$ is in $\\#\mathrm{P}$, $\\#\mathrm{P}$-complete under metric
reductions, and has a polynomial-time parsimonious reduction to
$\\#\mathrm{SAT}$ (Theorem 1.9).

The results that the paper cites are proved as well, among them the
transversality of generic translates of Schubert cells (Kleiman's theorem in
the form the paper uses), Springer's multiplication rule and Monk's rule, the
equality of the generic intersection counts with the structure constants of
Schubert polynomials, Macdonald's block-sum formula and the two-box column
Pieri rule, the nullity of the zero sets of real-analytic functions, the
parsimonious Cook–Levin theorem, the range-avoidance construction of Chen,
Hirahara, Li and Ren, Milnor's bound on the components of real algebraic sets, a
roadmap bound on the length of paths in them, Renegar's parallel quantifier
elimination, Neff's parallel root approximation, Borodin's simulation of
circuits in small space and the prime isolation lemma of Buhrman, Fortnow and
Laplante. Every other
statement of the paper is formalized too: its definitions, lemmas, the
displayed equations its proofs use and the claims made in its prose, 178
entries in all, listed in [docs/STATEMENTS.md](docs/STATEMENTS.md). Five
statements that rest on results of other authors, and that no proof uses, are
not formalized (see [Every other statement](#every-other-statement)).

These results are proved with no hypotheses beyond Lean's standard axioms,
except that Theorem 1.9 assumes Zimand's circuit hardness hypothesis or
$\mathsf{SH}(\mathrm{NP},1)$, Proposition 6.7 assumes Zimand's hypothesis and
Proposition A.1 assumes $\mathsf{SH}(\mathrm{NP},1)$, as in the paper. These
hypotheses are hypotheses of the Lean theorems, not axioms. The development uses Lean **4.35.0-rc3**, a pinned
version of **Mathlib**, and the **Tau Ceti** library. Lean 4.35.0-rc3 is a
release candidate; the pin may move to the stable Lean 4.35.0 release.

Its nineteen general libraries are independent of the paper and may be of use
beyond it; see [Libraries](#libraries).

## AI assistance and verification

**I used GPT-6.1 Sol, GPT-6.2 Sol and Claude Opus 5.5 to help construct the
Lean files.** I reviewed all definitions, hypotheses, and theorem statements to
check that they faithfully express the intended mathematics, including the
results of the paper listed below.

The development was compiled with Lean, and the axiom dependencies of every
declaration were audited: they use only `propext`, `Classical.choice`, and
`Quot.sound`, with no `sorry`-based proofs or additional unproved axioms.
The mathematical review addresses the correspondence between the formal
statements and the paper, which Lean's proof checking alone does not establish.

## Main results

The entry point is
[SchubertSandwich/Paper/Main.lean](SchubertSandwich/Paper/Main.lean), which
imports every result of the paper; [docs/STATEMENTS.md](docs/STATEMENTS.md)
lists each statement of the paper with its Lean counterparts.

```lean
import SchubertSandwich.Paper.Main

open Sandwich

#check lowBitsTheorem_spec
#check schubertOddComplete_spec
#check exactCountingHardness
#check sandwich
#check adviceCounting_spec
#check oracleCounting_spec
#check threshold_spec
#check conditionalSchubert
```

Names below are relative to the namespace `Sandwich` of the paper. Names in the
general libraries are written in full, with their namespaces, and so are the
classes `Complexity.FP`, `Complexity.P` and `Complexity.NP` of complexitylib.

### Notation

Permutations of $\[n\]$ are permutations of $\lbrace0,\ldots,n-1\rbrace$, the
value $i$ standing for $i+1$, and $w\_0$ is the reversal `Fin.revPerm`
(Mathlib). The length $\ell(w)$ is the number of inversions. Flags are complete
flags in $\mathbb{C}^n$, and the Schubert variety $X\_w$ is the set of complex
points of the scheme-theoretic closure of the orbit $BwB/B$ of the group $B$ of
upper triangular matrices in the flag scheme. The coefficient $c^w\_{u,v}$ is
$0$ when $\ell(w)\ne\ell(u)+\ell(v)$; otherwise it is the number of points of
a generic intersection $\rho X\_{w\_0u}\cap gX\_{w\_0v}\cap hX\_w$ of translates,
which are translates of $X^u$, $X^v$ and $X^{w\_0w}$: for every invertible
$\rho$ there is a nonzero polynomial in the entries of pairs of matrices such
that, for every pair $(g,h)$ of invertible matrices at which it does not
vanish, the intersection has exactly $c^w\_{u,v}$ points (Lemma 3.1). The paper
defines $c^w\_{u,v}$ by the product of Schubert classes in the cohomology of the
flag variety, equivalently, by Borel's presentation, as the coefficient of
$\mathfrak S\_w$ in $\mathfrak S\_u\mathfrak S\_v$. The Lean development proves
that the generic count is this Schubert-polynomial structure constant
(`SchubertIntersections.schubertCoefficient_eq_structureConst`); the
cohomology ring itself is not formalized.

Inputs are bitstrings (`List Bool`). A triple is encoded as in the paper: the
rank and the $3n$ entries, each a positive integer with $b$ binary digits
written as $1^b0$ followed by its digits. The function $\mathrm{Schubert}$ is
`schubert`: it returns $c^w\_{u,v}$ on a valid encoding and $0$ on every other
string. Running times are those of complexitylib's deterministic multi-tape
Turing machines on binary inputs: a function is in `Complexity.FP` if such a
machine computes it in polynomial time, and a language is in `Complexity.P`
if its indicator is in `Complexity.FP`. A function in $\\#\mathrm{P}$ counts
the witnesses of length exactly $p(\lvert x\rvert)$, for a polynomial $p$, that
a verifier in `Complexity.P` accepts together with the input. A metric
reduction of $f$ to $g$ is a pair of functions in `Complexity.FP`, a query map
$\varphi$ and a finishing map $\psi$, with $f(x)=\psi(x,g(\varphi(x)))$, counts
written in binary.

| Paper | Lean |
| --- | --- |
| $u,v,w\in S\_n$ | `u v w : Equiv.Perm (Fin n)` |
| $\ell(w)$; $w\_0$ | `Schubert.FinPermutation.length w`; `Fin.revPerm` |
| $c^w\_{u,v}$ | `SchubertIntersections.schubertCoefficient u v w` |
| $\mathfrak S\_w$; the coefficient of $\mathfrak S\_w$ in $\mathfrak S\_u\mathfrak S\_v$ | `SchubertPolynomial.schubert`; `SchubertPolynomial.structureConst` |
| $\mathrm{Schubert}$ | `schubert` |
| Monk inputs; single-cycle Pieri inputs | `NonadjacentSchubertCode`; `SingleCyclePieriCode` |
| $\mathrm{SchubertOdd}$; $\mathrm{SchubertThreshold}$ | `schubertOdd`; `schubertThreshold` |
| $\\#\mathrm{SAT}$ on $3$-CNF formulas; the zero-one permanent | `Permanents.threeCNFCount`; `Permanents.perm01` |
| $\mathrm{FP}$; $\mathrm{P}$; $\mathrm{NP}$ | `Complexity.FP`; `Complexity.P`; `Complexity.NP` |
| $\\#\mathrm{P}$; $\mathrm{GapP}$; $\oplus\mathrm{P}$ | `RelativizedClasses.SharpP`; `RelativizedClasses.GapP`; `RelativizedClasses.ParityP` |
| Metric reductions; $\\#\mathrm{P}$-hard and $\\#\mathrm{P}$-complete under them | `RelativizedClasses.MetricReduction`; `RelativizedClasses.MetricSharpPHard`, `RelativizedClasses.MetricSharpPComplete` |
| Many-one reductions; $\oplus\mathrm{P}$-complete | `RelativizedClasses.ManyOneReduction`; `RelativizedClasses.ParityPComplete` |
| $\mathrm{BP}\cdot\\#\mathrm{P}$; $\\#\mathrm{P}/\mathrm{poly}$ | `RelativizedClasses.BPSharpP`; `RelativizedClasses.SharpPPoly` |
| $\\#\mathrm{P}$ relative to an oracle, with one query per branch | `RelativizedClasses.SharpPRelOneQuery` |
| $\mathrm{E}$; $\mathrm{PSPACE}$-complete | `RelativizedClasses.E`; `RelativizedClasses.PSPACEComplete` |
| Boolean circuits with membership gates | `RelativizedClasses.OracleCircuit` |
| Zimand's circuit hardness hypothesis | `RelativizedClasses.ZimandCircuit` |
| Korten and Santhanam's $\mathsf{SH}(\mathrm{NP},1)$ | `StrongHardness.StrongHardnessNP` |

### Theorem 1.1: $\\#\mathrm{SAT}$ modulo $2^s$ on single-cycle Pieri inputs

Given $x=(F,1^s)$, where $F$ is a $3$-CNF formula and $s\ge1$, one can
construct in deterministic polynomial time a single-cycle Pieri input
$\mathbf w=(u,v;w)$ such that

$$
c^w\_{u,v}\equiv\\#\mathrm{SAT}(F)\pmod{2^s}.
$$

The function $\\#\mathrm{SAT}$ on $3$-CNF formulas admits a polynomial-time
metric reduction to $\mathrm{Schubert}$ using a single exact query on a
single-cycle Pieri input.

A single-cycle Pieri input (`SingleCyclePieriCode`, `IsSingleCyclePieri`) is a
valid encoding of a triple in which $v$ is a product of factors
$s\_{k-1}s\_k$ whose indices $k$ differ pairwise by at least three, and
$u^{-1}w$ is a single cycle of length $\ell(w)-\ell(u)+1$. A formula is given
with its number $N$ of variables, and `Permanents.threeCNFCount` is the number
of satisfying assignments in $\lbrace0,1\rbrace^N$ on a valid encoding of a
$3$-CNF formula and $0$ on every other string.

The proof follows the paper: the constraint multigraph of Construction 2.1
turns satisfying assignments into orientations with prescribed indegrees
(Lemma 2.3), these into interval allocations of labeled jobs with the count
preserved modulo $2^s$ (Lemma 2.4), and the allocations into the chains
counted by the two-box column Pieri rule (2.11) for one coefficient
(Lemma 2.12), using the interval endpoint word of Section 2.2 and the product
of Schubert polynomials at spaced cuts (Lemma 2.10). Macdonald's block-sum
formula and the two-box column Pieri rule are proved for Schubert
polynomials in the `SchubertPolynomials` library and transferred to the
generic counts.

These declarations are in `Sandwich`, `Permanents` and `SchubertPolynomial`
([SATCountingMetric.lean](SchubertSandwich/Paper/SATCountingMetric.lean),
[PieriTripleSpec.lean](SchubertSandwich/Paper/PieriTripleSpec.lean),
[PieriAllocationEquiv.lean](SchubertSandwich/Paper/PieriAllocationEquiv.lean),
[IntervalEndpointWord.lean](SchubertSandwich/Paper/IntervalEndpointWord.lean),
[OrientationModelSpec.lean](SchubertSandwich/Permanents/OrientationModelSpec.lean),
[OrientationSpec.lean](SchubertSandwich/Permanents/OrientationSpec.lean),
[BipartiteIntervalReduction.lean](SchubertSandwich/Permanents/BipartiteIntervalReduction.lean),
[SpacedCuts.lean](SchubertSandwich/SchubertPolynomials/Products/SpacedCuts.lean),
[BlockSum.lean](SchubertSandwich/SchubertPolynomials/Products/BlockSum.lean),
[Pieri.lean](SchubertSandwich/SchubertPolynomials/Products/Pieri.lean)).

| Declaration | Result |
| --- | --- |
| `lowBitsTheorem_spec` | All of Theorem 1.1 |
| `satCountingMetricReduction_restricted` | The metric reduction, with its query on a single-cycle Pieri input |
| `Permanents.constraintMultigraph_spec` | Construction 2.1: the constraint multigraph |
| `Permanents.satOrientation_spec` | Lemma 2.3: satisfying assignments and orientations |
| `Permanents.bipartiteIntervalReduction_spec` | Lemma 2.4: orientations and interval allocations modulo $2^s$ |
| `SchubertPolynomial.spacedCutProduct` | Lemma 2.10: Schubert polynomials at spaced cuts |
| `SchubertPolynomial.schubert_mul_of_disjoint_intervals` | Macdonald's block-sum formula |
| `SchubertPolynomial.structureConst_column` | The two-box column Pieri rule (2.11) |
| `pieriAllocationReduction_spec` | Lemma 2.12: the single-cycle Pieri input counts the allocations |

### Corollary 1.2: $\mathrm{SchubertOdd}$ is $\oplus\mathrm{P}$-complete

$\mathrm{SchubertOdd}$ is $\oplus\mathrm{P}$-complete under polynomial-time
many-one reductions, even when restricted to single-cycle Pieri inputs.

`schubertOdd` is the language of the bitstrings at which `schubert` is odd,
and `schubertOddPieri` its intersection with the single-cycle Pieri inputs. A
language is in $\oplus\mathrm{P}$ if it is the set of inputs at which some
function in $\\#\mathrm{P}$ is odd (`RelativizedClasses.ParityP`). Hardness
comes from Theorem 1.1 with $s=1$ and the $\oplus\mathrm{P}$-completeness of
odd $3$-CNF counts, proved from the parsimonious Cook–Levin theorem.
Membership uses the $\mathrm{GapP}$ upper bound that the paper cites from Pak
and Robichaux: it is proved here, by writing every structure constant of
Schubert polynomials as the number of positive minus the number of negative
divided-difference paths. The paper's remark that a parsimonious reduction to
the permanent of an integer matrix would give $\mathrm{P}=\oplus\mathrm{P}$
is `noParsimoniousPermanent_spec`.

These declarations are in `Sandwich`, `Permanents` and `RelativizedClasses`
([SATParityReduction.lean](SchubertSandwich/Paper/SATParityReduction.lean),
[SchubertOddPieri.lean](SchubertSandwich/Paper/SchubertOddPieri.lean),
[SchubertGapP.lean](SchubertSandwich/Paper/SchubertGapP.lean),
[OddThreeCNF.lean](SchubertSandwich/Permanents/OddThreeCNF.lean),
[Parity.lean](SchubertSandwich/RelativizedClasses/Parity.lean)).

| Declaration | Result |
| --- | --- |
| `schubertOddComplete_spec` | All of Corollary 1.2, for $\mathrm{SchubertOdd}$ and for its restriction |
| `schubert_mem_GapP` | $\mathrm{Schubert}\in\mathrm{GapP}$ |
| `Permanents.oddThreeCNF_parityHard` | Odd $3$-CNF counts are $\oplus\mathrm{P}$-hard |
| `noParsimoniousPermanent_spec` | No parsimonious reduction to the integer permanent unless $\mathrm{P}=\oplus\mathrm{P}$ |

### Theorem 1.3: the permanent and Monk inputs

The zero-one permanent admits a polynomial-time metric reduction to
$\mathrm{Schubert}$ using a single exact query on a Monk input. Under these
reductions, $\mathrm{Schubert}$ is $\\#\mathrm{P}$-hard, and its restriction to
Monk inputs is $\\#\mathrm{P}$-complete.

A Monk input (`NonadjacentSchubertCode`) is a valid encoding of a triple in
which $v$ is a product of pairwise nonadjacent simple reflections, and
`schubertNonadj` equals `schubert` on these strings and $0$ elsewhere. The
zero-one permanent `Permanents.perm01` is the permanent on a valid encoding of
a square zero-one matrix and $0$ on every other string.

The proof follows the paper: the zero-one permanent is a $3$-CNF count, the
allocation construction of Theorem 1.1 turns it into the permanent of an
interval matrix with $2^S$ perfect matchings per allocation (2.20), and
Lemma 2.19 realizes that permanent as one coefficient on a Monk input, through
Monk's rule (2.18). Monk's rule is proved for the generic intersection counts
and, through the identification with Schubert polynomials, from the
polynomial side as well. The paper's remark on Turing reductions through the
result of Liu and Meng is `intervalTuringHardness_spec`, which proves the
$\\#\mathrm{P}$-hardness on Monk inputs under Turing reductions from the
metric reduction instead.

These declarations are in `Sandwich`, `Permanents` and `SchubertIntersections`
([ExactCountingHardness.lean](SchubertSandwich/Paper/ExactCountingHardness.lean),
[RestrictedSchubert.lean](SchubertSandwich/Paper/RestrictedSchubert.lean),
[IntervalSchubertReduction.lean](SchubertSandwich/Paper/IntervalSchubertReduction.lean),
[RestrictedSchubertCounting.lean](SchubertSandwich/Paper/RestrictedSchubertCounting.lean),
[AllocationIntervalReduction.lean](SchubertSandwich/Permanents/AllocationIntervalReduction.lean),
[AllocationMatrix.lean](SchubertSandwich/Permanents/AllocationMatrix.lean),
[MatrixCNFCode.lean](SchubertSandwich/Permanents/MatrixCNFCode.lean),
[ValiantHardness.lean](SchubertSandwich/Permanents/ValiantHardness.lean),
[DivisorCoefficient.lean](SchubertSandwich/SchubertIntersections/DivisorCoefficient.lean)).

| Declaration | Result |
| --- | --- |
| `exactCountingHardness` | All of Theorem 1.3 |
| `Permanents.permanentAllocationMetricReduction` | The zero-one permanent reduces to interval permanents of allocations |
| `Permanents.permanentThreeCNF_spec` | The permanent as a $3$-CNF count |
| `Permanents.AllocationIntervals.permanent_eq` | Equation (2.20): $\mathrm{per}(M)=2^SA$ |
| `intervalSchubert_spec` | Lemma 2.19: an interval permanent as one coefficient on a Monk input |
| `SchubertIntersections.monkRule_spec` | Monk's rule (2.18) for the generic counts, and $c^w\_{u,v}$ as a number of paths when $v$ is a Monk factor |
| `SchubertPolynomial.monk_expansion` | Monk's rule for Schubert polynomials |
| `restrictedSchubertSharpP_spec` | Monk inputs are recognized in polynomial time, and $\mathrm{Schubert}$ on them is in $\\#\mathrm{P}$ |
| `Permanents.perm01_metric_complete` | The zero-one permanent is $\\#\mathrm{P}$-complete under metric reductions |

### Theorem 1.4: a common-witness $\mathrm{BP}\cdot\\#\mathrm{P}$ sandwich

For a Schubert input $\mathbf w=(u,v;w)$ and an integer $s\ge1$, write
$x=(\mathbf w,1^s)$. There are two FP-computable length functions
$\ell\_{\mathrm{seed}},\ell\_{\mathrm{wit}}$, bounded by polynomials in
$\lvert x\rvert$, and two deterministic polynomial-time predicates
$\mathrm{ACC}\_{\mathrm{low}}$ and $\mathrm{ACC}\_{\mathrm{up}}$ on
triples $(x,R,W)$, such that for every seed
$R\in\lbrace0,1\rbrace^{\ell\_{\mathrm{seed}}(x)}$ the sets
$\mathcal L\_{\mathrm{bin}}(x,R)$ and $\mathcal U\_{\mathrm{bin}}(x,R)$ of
witnesses $W\in\lbrace0,1\rbrace^{\ell\_{\mathrm{wit}}(x)}$ accepted by the two
predicates satisfy

$$
\mathcal L\_{\mathrm{bin}}(x,R)\subseteq\mathcal U\_{\mathrm{bin}}(x,R),\qquad\lvert\mathcal L\_{\mathrm{bin}}(x,R)\rvert\le\mathrm{Schubert}(\mathbf w)\le\lvert\mathcal U\_{\mathrm{bin}}(x,R)\rvert,
$$

and, for a uniformly chosen seed,

$$
\mathbb E\_R\left\[\lvert\mathcal U\_{\mathrm{bin}}(x,R)\setminus\mathcal L\_{\mathrm{bin}}(x,R)\rvert\right\]\le2^{-s}.
$$

Consequently, both cardinalities equal $\mathrm{Schubert}(\mathbf w)$
simultaneously with probability at least $1-2^{-s}$. In particular,
$\mathrm{Schubert}\in\mathrm{BP}\cdot\\#\mathrm{P}$.

The predicates are `acceptLower` and `acceptUpper`, Boolean functions of three
bitstrings, and the languages of the triples they accept, read through a fixed
pairing of bitstrings, are in `Complexity.P`. The input $\mathbf w$ is an
arbitrary bitstring and $x$ pairs it with $1^s$. The lengths are
`rawSeedLength` and `rawWitnessLength`, whose unary values are computable in
polynomial time, and their sum is bounded by $C(\lvert x\rvert+1)^k$. The
witness sets are `binaryLowerWitnesses` and `binaryUpperWitnesses`, the
expectation is the average over all $2^{\ell\_{\mathrm{seed}}(x)}$ seeds, and
the probability is the proportion of seeds at which both counts equal
$\mathrm{Schubert}(\mathbf w)$. A function is in
$\mathrm{BP}\cdot\\#\mathrm{P}$ (`RelativizedClasses.BPSharpP`) if it equals,
with probability at least $2/3$ over a seed of polynomial length, a
$\\#\mathrm{P}$ function of the input and the seed.

The proof follows the paper. For a balanced input of rank $n\ge2$, the generic
intersection has $c^w\_{u,v}$ points (Lemma 3.1), the fiber of the Schubert
evaluation map over almost every pair of unitary matrices has $c^w\_{u,v}$
points (Lemma 3.8), and so does the fiber of the target map over almost every
point of the box $B$ (Corollary 3.15). The cubes of Section 4 give the
pointwise bounds at every point of $B$ (Lemma 4.14), with at most $d^d$
witnesses per cube (Lemma 3.19). The discrepancy intervals (Lemma 5.2) and the
decoder (Lemma 5.5) describe every pair $(R,W)$ accepted only by the upper test
by $s$ fewer bits than the seed, which bounds the expected gap; Markov's
inequality gives the last clause, and $s=2$ with padded seeds gives
$\mathrm{BP}\cdot\\#\mathrm{P}$. The difference of the two counts is itself a
$\\#\mathrm{P}$ function (`bpCounting_spec`).

These declarations are in `Sandwich`, `CompactIncidence`, `CubeCovers` and
`RelativizedClasses`
([Sandwich.lean](SchubertSandwich/Paper/Sandwich.lean),
[CommonWitnesses.lean](SchubertSandwich/Paper/CommonWitnesses.lean),
[RawSandwich.lean](SchubertSandwich/Paper/RawSandwich.lean),
[RawPointwise.lean](SchubertSandwich/Paper/RawPointwise.lean),
[DiscrepancyCounts.lean](SchubertSandwich/Paper/DiscrepancyCounts.lean),
[PointwiseSpec.lean](SchubertSandwich/Paper/PointwiseSpec.lean),
[DiscrepancyEncoding.lean](SchubertSandwich/Paper/DiscrepancyEncoding.lean),
[DyadicSlabTableCorrect.lean](SchubertSandwich/Paper/DyadicSlabTableCorrect.lean),
[CoefficientCap.lean](SchubertSandwich/Paper/CoefficientCap.lean),
[CountingConsequences.lean](SchubertSandwich/Paper/CountingConsequences.lean),
[UnitaryIntersectionCount.lean](SchubertSandwich/CompactIncidence/UnitaryIntersectionCount.lean),
[PolarEvaluationFibers.lean](SchubertSandwich/CompactIncidence/PolarEvaluationFibers.lean),
[RealEvaluationFibers.lean](SchubertSandwich/CompactIncidence/RealEvaluationFibers.lean),
[Randomized.lean](SchubertSandwich/RelativizedClasses/Randomized.lean),
[SeedPadding.lean](SchubertSandwich/RelativizedClasses/SeedPadding.lean)).

| Declaration | Result |
| --- | --- |
| `sandwich` | All of Theorem 1.4 |
| `acceptLower`, `acceptUpper`, `rawSeedLength`, `rawWitnessLength` | The two predicates and the two lengths |
| `raw_sandwich_counts` | The same bounds for every paired input, including the rank-one and rejected inputs |
| `CompactIncidence.unitaryIntersectionCount_spec` | Lemma 3.1 |
| `CompactIncidence.compactEvaluation_spec` | Lemma 3.8 |
| `CompactIncidence.evIm_genericFiberCount_spec` | Corollary 3.15 |
| `coefficientCap_spec` | Lemma 3.19: $c^w\_{u,v}\le d^d$ |
| `pointwise_spec` | Lemma 4.14 |
| `discrepancyIntervals_spec` | Lemma 5.2 |
| `discrepancyEncoding_spec` | Lemma 5.5 |
| `raw_gap_average_le` | The bound on the expected gap |
| `bpCounting_spec` | $\mathrm{Schubert}\in\mathrm{BP}\cdot\\#\mathrm{P}$, and the gap as a $\\#\mathrm{P}$ count |
| `RelativizedClasses.mem_BPSharpP_of_seedCounts` | Padding the seeds to a common polynomial length |

### Remark 5.8: $\mathrm{Schubert}$ is in $\\#\mathrm{P}/\mathrm{poly}$

Theorem 1.4 gives $\mathrm{Schubert}\in\\#\mathrm{P}/\mathrm{poly}$: on inputs
of length $m$, take $s=m+1$; the union bound over the inputs of length $m$ gives
one seed at which both counts are exact for all of them, used as advice. This
is `adviceCounting_spec`, which states membership in
`RelativizedClasses.SharpPPoly`, polynomial-time witness counts with advice of
polynomial length depending only on the input length, and exhibits the seed.
The general step is `RelativizedClasses.mem_SharpPPoly_of_goodSeeds`. These
declarations are in `Sandwich` and `RelativizedClasses`
([CountingConsequences.lean](SchubertSandwich/Paper/CountingConsequences.lean),
[Advice.lean](SchubertSandwich/RelativizedClasses/Advice.lean)).

### Theorem 1.7: exact counting with one NP query

We have $\mathrm{Schubert}\in\\#\mathrm{P}^{\mathrm{NP}}$, with at most one
$\mathrm{NP}$ query per nondeterministic branch. In particular, if
$\mathrm{Schubert}\notin\\#\mathrm{P}$, then $\mathrm{P}\ne\mathrm{NP}$.

The first clause states that $\mathrm{Schubert}$ is in
`RelativizedClasses.SharpPRelOneQuery` for some language in `Complexity.NP`: it
counts the witnesses of polynomial length accepted by a verifier that computes,
in polynomial time from the input and the witness, a single query to the
oracle, and then decides in polynomial time from the input, the witness and the
answer. Each nondeterministic branch is a witness, so each branch makes one
query. The second clause is the statement of the paper; its proof simulates the
query in polynomial time when $\mathrm{P}=\mathrm{NP}$, since a polynomial-time
oracle adds no counting functions (`RelativizedClasses.SharpPRel_eq_SharpP`).

As in the paper (Section 5.3), the seed map, built from the decoder of
Lemma 5.5 for $s=1$, has one more output bit than input bits and every seed at
which the two counts differ in its range. The failure record of Chen,
Hirahara, Li and Ren for the doubling map, followed by the reverse walk,
determines a seed outside that range, at which the lower count is exact. The
correct record is unique, every incorrect record has a refutation checkable in
polynomial time, and a single $\mathrm{NP}$ query decides whether a proposed
record is correct. The construction of Chen, Hirahara, Li and Ren is proved in
the `RangeAvoidance` library for every polynomial-time family of expanding
maps.

These declarations are in `Sandwich`, `RangeAvoidance` and `RelativizedClasses`
([OracleCounting.lean](SchubertSandwich/Paper/OracleCounting.lean),
[OneQueryRequest.lean](SchubertSandwich/Paper/OneQueryRequest.lean),
[CompressionSpec.lean](SchubertSandwich/Paper/CompressionSpec.lean),
[DoublingSpec.lean](SchubertSandwich/RangeAvoidance/DoublingSpec.lean),
[PostorderSpec.lean](SchubertSandwich/RangeAvoidance/PostorderSpec.lean),
[RecordSpecs.lean](SchubertSandwich/RangeAvoidance/RecordSpecs.lean),
[OneQuery.lean](SchubertSandwich/RelativizedClasses/OneQuery.lean)).

| Declaration | Result |
| --- | --- |
| `oracleCounting_spec` | All of Theorem 1.7 |
| `schubert_mem_SharpPRelOneQuery`, `schubert_mem_SharpP_of_P_eq_NP` | The two clauses |
| `RelativizedClasses.SharpPRelOneQuery`, `RelativizedClasses.SharpPRelOneQuery_subset_SharpPRel` | One-query counting classes, contained in the counting classes with adaptive queries |
| `seedMap_spec` | The seed map, whose range contains every seed with a discrepancy |
| `RangeAvoidance.doublingMap_spec` | The doubling map |
| `RangeAvoidance.postorderFailure_spec` | The failure record of Chen, Hirahara, Li and Ren |
| `RangeAvoidance.reverseWalk_spec` | The reverse walk, the unique correct record, and the omitted seed |

### Corollary 1.8: thresholds in $\mathrm{NP}$

For every fixed polynomial $f$, the restriction of $\mathrm{SchubertThreshold}$
to inputs $y=(\mathbf w,k)$ satisfying $k\le f(\lvert y\rvert)$ belongs to
$\mathrm{NP}$.

`schubertThreshold` is the language of the strings that pair a Schubert input
with the binary digits of a positive integer $k$, least significant first, such
that $\mathrm{Schubert}(\mathbf w)\ge k$, and `boundedSchubertThreshold f` its
restriction to $k\le f(\lvert y\rvert)$, for a polynomial $f$ with
nonnegative integer coefficients. As in the paper, a certificate is a seed and
$k$ lower witnesses in strictly increasing order, checked with
$\mathrm{ACC}\_{\mathrm{low}}$ for $s=1$. These declarations are in
`Sandwich`
([ThresholdNP.lean](SchubertSandwich/Paper/ThresholdNP.lean),
[ThresholdInput.lean](SchubertSandwich/Paper/ThresholdInput.lean),
[ThresholdVerifier.lean](SchubertSandwich/Paper/ThresholdVerifier.lean)).

| Declaration | Result |
| --- | --- |
| `threshold_spec` | All of Corollary 1.8 |
| `schubertThreshold`, `boundedSchubertThreshold` | The problem and its restriction |
| `thresholdVerifier_mem_P`, `thresholdVerifier_sound`, `thresholdCertificate_exists` | The verifier and its certificates |

### Theorem 1.9: counting under a hardness hypothesis

Under either Zimand's circuit hardness hypothesis or Korten and Santhanam's
$\mathsf{SH}(\mathrm{NP},1)$, $\mathrm{Schubert}\in\\#\mathrm{P}$.
Consequently, $\mathrm{Schubert}$ is $\\#\mathrm{P}$-complete under
polynomial-time metric reductions and admits a deterministic polynomial-time
parsimonious reduction to $\\#\mathrm{SAT}$.

The two hypotheses are hypotheses of this theorem, not axioms of the
formalization: `conditionalSchubert` proves the implication
`RelativizedClasses.ZimandCircuit ∨ StrongHardness.StrongHardnessNP →
ZimandSchubertConclusion`, and `zimandSchubert` is its case under Zimand's
hypothesis. The hypotheses are the ones stated in the paper:

- `RelativizedClasses.ZimandCircuit`: there are a language $\mathrm{Hard}$ in
  $\mathrm E=\mathrm{DTIME}(2^{O(k)})$, a language $\mathrm{SpaceComplete}$
  complete for $\mathrm{PSPACE}$ under polynomial-time many-one reductions,
  and an integer $c\gt0$ such that, for every sufficiently large $k$, every
  circuit with membership gates for $\mathrm{SpaceComplete}$
  (`RelativizedClasses.OracleCircuit`) that decides $\mathrm{Hard}$ on
  $\lbrace0,1\rbrace^k$ has size $S$ with $2^k\le S^c$, the size counting the
  gates and the input wires of the membership gates.
- `StrongHardness.StrongHardnessNP`: there are positive integers $p$ and $q$
  such that, for every admissible time bound $T$ and output length $\ell$
  (`StrongHardness.HardnessBounds`), some family of words $f\_n$ of length
  $\ell(n)$ is printed from $1^n$ by a deterministic machine within time $T(n)$,
  while for each deterministic machine with a $\mathrm{SAT}$ oracle, from some
  $n$ on, no run of $t$ steps with $t^q\le T(n)^p$ and advice of length $m$ with
  $m^q\le\ell(n)^p$ prints $f\_n$ from $1^n$. This is the paper's hypothesis
  with $\epsilon=p/q$; for a polynomial time bound, $\ell(n)=n$.

Writing the exponent as $\delta=1/c$ gives the paper's $2^{\delta k}$;
`RelativizedClasses.zimandHypotheses_spec` proves the hypothesis equivalent to
its version with a positive real exponent, and that it implies
$\mathrm{PSPACE}\ne\mathrm{EXP}$, as the paper records
(`RelativizedClasses.pspace_ne_exp_of_zimandCircuit`).
`ZimandSchubertConclusion` has three parts: $\mathrm{Schubert}\in\\#\mathrm{P}$,
$\\#\mathrm{P}$-completeness under metric reductions, and an FP map $q$ with
$\\#\mathrm{SAT}(q(x))=\mathrm{Schubert}(x)$ for every string $x$, where
$\\#\mathrm{SAT}$ (`Permanents.boundedCNFCount`) counts the satisfying
assignments of a CNF formula given with $1^N$ for its number $N$ of variables
and is $0$ on strings that do not encode such a formula.

The proof follows the paper. If the target $t$ and the tolerance $\tau$ keep
$t$ away from the exceptional values, the fiber count at $t$ is
$c^w\_{u,v}$ (Lemma 6.2) and is counted by a polynomial-time verifier
(Lemma 6.3 and (6.9)). Proposition 6.7 computes such a pair $(t,\tau)$ from
$1^n$ for all large $n$: the truth table of $\mathrm{Hard}$ is written into the
coordinates of $t$ (6.23), and Lemma 6.6, built from Lemmas 6.27, 6.30, 6.32
and 6.34, turns any balanced triple whose exceptional values come within
$\tau$ of $t$ into a small circuit with membership gates for
$\mathrm{SpaceComplete}$ computing that truth table, which the circuit form of
the hypothesis forbids (6.8). The parsimonious Cook–Levin theorem then gives
the reduction to $\\#\mathrm{SAT}$, and Theorem 1.1 gives the hardness. The
results the proof cites are proved here as well: Milnor's bound on connected
components, the roadmap bound on path lengths in real algebraic sets,
Renegar's quantifier elimination, Neff's approximation of real roots,
Borodin's simulation of circuits in small space, and the
parsimonious Cook–Levin theorem.

Under $\mathsf{SH}(\mathrm{NP},1)$, Proposition A.1 computes such a pair
instead, again as in the paper: the target is $t(f\_L)$ for the hard word $f\_L$
of length $L=2^{D\lceil\log\_2 n\rceil}$, with tolerance $\tau/4$. Lemma 6.34
bounds the number of words of length $L$ whose targets come within $\tau$ of
an exceptional value, a polynomial-time certificate check accepts a set
$\mathcal S$ of words with
$\mathcal B\_{\tau/4}\subseteq\mathcal S\subseteq\mathcal B\_\tau$ (A.2), and a
prime $p$ that isolates $f\_L$ in $\mathcal S$ (Buhrman, Fortnow and Laplante)
lets a machine with a $\mathrm{SAT}$ oracle recover $f\_L$ bit by bit from the
advice $(n,p,f\_L\bmod p)$, which the hypothesis forbids for large $n$ if
$f\_L\in\mathcal B\_{\tau/4}$. The isolation lemma is proved here as well.

These declarations are in `Sandwich`, `RelativizedClasses`, `StrongHardness`,
`LinearProgramming`, `Permanents` and `RealAlgebraicSets`
([ConditionalCountingTheorem.lean](SchubertSandwich/Paper/ConditionalCountingTheorem.lean),
[ShnpTargetSelection.lean](SchubertSandwich/Paper/ShnpTargetSelection.lean),
[ShnpQuarterTarget.lean](SchubertSandwich/Paper/ShnpQuarterTarget.lean),
[ShnpTableBitCount.lean](SchubertSandwich/Paper/ShnpTableBitCount.lean),
[ShnpCertifier.lean](SchubertSandwich/Paper/ShnpCertifier.lean),
[PrimeIsolation.lean](SchubertSandwich/StrongHardness/PrimeIsolation.lean),
[IsolatingDecoder.lean](SchubertSandwich/StrongHardness/IsolatingDecoder.lean),
[HardnessHypothesis.lean](SchubertSandwich/StrongHardness/HardnessHypothesis.lean),
[SylvesterCriterion.lean](SchubertSandwich/LinearProgramming/Matrix/SylvesterCriterion.lean),
[ConditionalTargetSelection.lean](SchubertSandwich/Paper/ConditionalTargetSelection.lean),
[ConditionalUniformTargetSelection.lean](SchubertSandwich/Paper/ConditionalUniformTargetSelection.lean),
[ConditionalRegularPersistence.lean](SchubertSandwich/Paper/ConditionalRegularPersistence.lean),
[ConditionalShiftWitnessSpec.lean](SchubertSandwich/Paper/ConditionalShiftWitnessSpec.lean),
[ConditionalTargetWitnessCount.lean](SchubertSandwich/Paper/ConditionalTargetWitnessCount.lean),
[ConditionalTargetIndex.lean](SchubertSandwich/Paper/ConditionalTargetIndex.lean),
[ConditionalHardTargetSeparation.lean](SchubertSandwich/Paper/ConditionalHardTargetSeparation.lean),
[ConditionalEndpointBit.lean](SchubertSandwich/Paper/ConditionalEndpointBit.lean),
[ComponentRounding.lean](SchubertSandwich/Paper/TargetPrefix/ComponentRounding.lean),
[ConditionalSequenceCount.lean](SchubertSandwich/Paper/ConditionalSequenceCount.lean),
[ConditionalTableBit.lean](SchubertSandwich/Paper/ConditionalTableBit.lean),
[ZimandHardness.lean](SchubertSandwich/RelativizedClasses/ZimandHardness.lean),
[ZimandSeparation.lean](SchubertSandwich/RelativizedClasses/ZimandSeparation.lean),
[ZimandCircuitSeparation.lean](SchubertSandwich/RelativizedClasses/ZimandCircuitSeparation.lean),
[CircuitCookLevinReduction.lean](SchubertSandwich/Permanents/CircuitCookLevinReduction.lean),
[Milnor.lean](SchubertSandwich/RealAlgebraicSets/Milnor.lean),
[Main.lean](SchubertSandwich/RealAlgebraicSets/RoadmapProof/Main.lean)).

| Declaration | Result |
| --- | --- |
| `conditionalSchubert` | All of Theorem 1.9 |
| `ConditionalSchubert`, `ZimandSchubertConclusion` | The implication and its conclusion |
| `zimandSchubert`, `ZimandSchubert` | The case of Zimand's hypothesis |
| `RelativizedClasses.ZimandCircuit` | Zimand's circuit hardness hypothesis |
| `StrongHardness.StrongHardnessNP` | Korten and Santhanam's $\mathsf{SH}(\mathrm{NP},1)$ |
| `RelativizedClasses.zimandHypotheses_spec` | The hypothesis is equivalent to its version with a real exponent and implies $\mathrm{PSPACE}\ne\mathrm{EXP}$ |
| `evIm_regularFiber_count` | Lemma 6.2 |
| `shiftedTargetExactCount_spec` | Lemma 6.3 |
| `conditionalTargetIndex` | Lemma 6.6 |
| `conditionalTargetSelection`, `ConditionalTargetSelection`, `HasUniformRegularTargets` | Proposition 6.7 |
| `shiftedTargetVerifierCount_eq_schubert` | Equation (6.9) |
| `Permanents.parsimonious_cookLevin`, `Permanents.sharpP_parsimonious_circuitCNF` | The parsimonious Cook–Levin theorem |
| `RealAlgebraicSets.componentCount_le_milnor` | Milnor's bound |
| `RealAlgebraicSets.componentPathLength` | The roadmap bound on path lengths |
| `shnpTargetSelection` | Proposition A.1 |
| `exists_shnpCertifier` | The certified cover (A.2) |
| `exists_nearExceptionalWords_card` | The bound on $\lvert\mathcal B\_\tau\rvert$ from Lemma 6.34 |
| `StrongHardness.exists_isolating_prime` | The isolating prime of Buhrman, Fortnow and Laplante |
| `StrongHardness.exists_isolatingDecoder` | The decoder with a $\mathrm{SAT}$ oracle |

### Every other statement

Every other statement of the paper is formalized as well, with five exceptions described
below. The formalized statements comprise:

- the definitions of Sections 1 to 6 and Appendix A, among them the input encoding, the classes $\\#\mathrm{P}$, $\mathrm{GapP}$, $\oplus\mathrm{P}$ and $\mathrm{BP}\cdot\\#\mathrm{P}$, the reductions, the Schubert evaluation map, the target coordinates, the cube predicates, the oracle machines of Section 6.3 and Korten and Santhanam's $\mathsf{SH}(\mathrm{NP},1)$;
- the lemmas, propositions and corollaries of Sections 2 to 6 and Appendix A;
- the displayed equations their proofs use;
- the claims made in the paper's prose;
- the results it cites, among them the transversality of generic translates (the paper's use of Kleiman's theorem), the Haar-nullity of non-general unitary pairs (Serre), the covering of Schubert varieties by Bott–Samelson images (Anderson and Fulton), Springer's multiplication rule, the evaluation of sine and cosine to $b$ bits (Brent and Zimmermann), Monk's rule, Macdonald's block-sum formula, the two-box column Pieri rule (Sottile), the reduction of the permanent to $3$-CNF (Welsh), Valiant's theorem, the parsimonious Cook–Levin theorem, the construction of Chen, Hirahara, Li and Ren, Milnor's bound, the quadratic encoding of arithmetic, Renegar's quantifier elimination, Neff's root approximation, Borodin's evaluation of circuits in small space, and the prime isolation lemma of Buhrman, Fortnow and Laplante.

[docs/STATEMENTS.md](docs/STATEMENTS.md) lists each statement, in the order of
the paper, with its Lean declarations and a short note where the Lean
statement or proof differs from the paper.

The five statements that are not formalized each rest on results of other
works that the paper cites without using them in any proof: Panova's theorem
that $\mathrm{Schubert}$ is $\\#\mathrm{P}$-hard under polynomial-time Turing
reductions, even for Grassmannian permutations (Section 1.2); the remark of
Section 1.2 that a parsimonious reduction from $\\#\mathrm{SAT}$ would force
$\mathrm{NP}=\mathrm{RP}$ (it uses Pak and Robichaux's theorem that
$\mathrm{SchubertVanishing}$ is in $\mathrm{coRP}$); the comparison in
Section 1.4 of Zimand's circuit lower bound with those of Impagliazzo and
Wigderson and of Klivans and van Melkebeek; the applications of Zimand's
hypothesis listed in Section 1.4; and the remark of Section 2.3 on integer matrices whose permanent is a fixed power of two times a
coefficient (it uses Valiant's algorithm for the permanent modulo $2^k$).

## Libraries

The Lean library `SchubertSandwich` is divided into twenty parts. Nineteen are
general libraries and do not import the twentieth, which contains the paper. `LinearProgramming`, `RationalRotations`, `FlagVarieties`,
`AnalyticNullSets`, `PolynomialSystems` and `CubeCovers` import no other
library. `Encodings` builds on `LinearProgramming`; `DyadicEvaluation` on
`LinearProgramming`, `Encodings` and `RationalRotations`; `Permutations` on
`FlagVarieties`; `SchubertPolynomials` on `FlagVarieties` and `Permutations`;
`RealAlgebraicSets` on `PolynomialSystems`; `SchubertIntersections` on
`FlagVarieties`, `Permutations`, `SchubertPolynomials`, `AnalyticNullSets` and
`PolynomialSystems`; `CompactIncidence` on `FlagVarieties`, `AnalyticNullSets`,
`SchubertIntersections` and `RationalRotations`; `ConditionalCounting` on
`CubeCovers` and `Encodings`; `RelativizedClasses` on `Encodings` and
`LinearProgramming`; `AlgebraicAlgorithms` on `Encodings`, `LinearProgramming`,
`PolynomialSystems`, `RealAlgebraicSets` and `RelativizedClasses`; and
`RangeAvoidance`, `Permanents` and `StrongHardness` on `Encodings` and
`RelativizedClasses`. The
results of other papers that the paper cites are proved in these libraries, so
a project can use them by importing the library, without the paper. Among them
are Milnor's bound on the number of connected components of a real algebraic
set, the roadmap bound on the length of paths in a component and Renegar's
quantifier elimination (`RealAlgebraicSets`); Neff's approximation of real
roots and a uniform parallel form of Renegar's quantifier elimination (`AlgebraicAlgorithms`);
Borodin's simulation of uniform circuits in small space, and Zimand's
hypothesis with the separation $\mathrm{PSPACE}\ne\mathrm{EXP}$ that it gives
(`RelativizedClasses`); Korten and Santhanam's $\mathsf{SH}(\mathrm{NP},1)$
and the prime isolation lemma of Buhrman, Fortnow and Laplante
(`StrongHardness`); the
parsimonious Cook–Levin theorem and Valiant's theorem on the zero-one permanent
(`Permanents`); the range-avoidance construction of Chen, Hirahara, Li and Ren
(`RangeAvoidance`); Monk's rule, Macdonald's block-sum formula, the two-box
column Pieri rule and the signed path counts behind membership in
$\mathrm{GapP}$ (`SchubertPolynomials`); Springer's multiplication rule, the
description of Schubert varieties by Bott–Samelson images (Anderson and
Fulton) and the nullity of proper Zariski-closed sets of unitary pairs
(`CompactIncidence`); and the approximation of sine and cosine of Brent and
Zimmermann (`DyadicEvaluation`).

### The LinearProgramming library

[SchubertSandwich/LinearProgramming/](SchubertSandwich/LinearProgramming)
(namespace `LinearProgramming`, 39 files) develops polynomial-time arithmetic
on families of fixed-width integer words: sums, products, powers, factorials
and quotients over polynomial ranges, vectors and matrices with polynomial-time
entries, the fraction-free Bareiss elimination for determinants, exact rational
inverses and row reduction, a deterministic normalized row certifying that
a matrix is singular or badly conditioned, and Sylvester's criterion for
positive definiteness, with the test of a lower bound on the least singular
value that it gives.

| Declaration | Result |
| --- | --- |
| `LinearProgramming.WordFn`, `LinearProgramming.WordFn.sum`, `LinearProgramming.WordFn.prod` | Integer families computable in polynomial time, closed under sums and products over polynomial ranges |
| `LinearProgramming.det_eq_mul_det_schur`, `LinearProgramming.bareissEntry_wordFn` | One step of Gaussian elimination, and the Bareiss entries in polynomial time |
| `LinearProgramming.slabNormal`, `LinearProgramming.slabNormal_bad_row_bound` | A normalized row $\lambda$ with $\lVert\lambda A\rVert\_1$ small when $A$ is singular or badly conditioned |
| `LinearProgramming.posDef_iff_leadingMinor_pos` | Sylvester's criterion: a real symmetric matrix is positive definite if and only if its leading principal minors are positive |
| `LinearProgramming.exists_unit_norm_le_iff_not_posDef` | For $c\ge0$, $\lVert Mx\rVert\le c$ for some unit vector $x$ if and only if $M^\top M-c^2I$ is not positive definite |

### The Encodings library

[SchubertSandwich/Encodings/](SchubertSandwich/Encodings) (namespaces
`Encodings` and `LinearProgramming`, 42 files) develops binary encodings and their polynomial-time
parsing: positive integers, bounded lists, lists and tables of bitstrings,
fixed-width fields, rational words, and permutations and triples of
permutations in one-line notation, with their validation, inversion counts and
adjacent sorting. It also decides in polynomial time the parity of an integer
determinant and whether a permutation is a single cycle of a given size.

| Declaration | Result |
| --- | --- |
| `Encodings.positiveIntCode`, `Encodings.permutationCode` | The encodings of positive integers and of triples of permutations |
| `Encodings.paperTripleValid_iff`, `Encodings.paperTripleToInternal_mem_FP` | The valid encodings, recognized and translated in polynomial time |
| `Encodings.fixedFieldsEquiv` | Fixed-length bitstrings as vectors of bounded fields |
| `Encodings.rationalWords_value` | Rationals as pairs of integer words |
| `Encodings.determinantOdd_fpPred` | Whether a square integer matrix with entries of polynomially many bits has odd determinant is decidable in polynomial time |
| `Encodings.oneCycleOfSize_fpPred` | Whether a permutation is a single cycle with support of a given size is decidable in polynomial time |

### The RationalRotations library

[SchubertSandwich/RationalRotations/](SchubertSandwich/RationalRotations)
(namespace `RationalRotations`, 10 files) studies the unitary $2\times2$
rotation with disk parameter $z$, whose entries are rational functions of the
real and imaginary parts of $z$: its factorization through the Bruhat cell, the
identification of the open unit disk with $\mathbb{C}$, polar coordinates, the
radial factors and their bounded derivatives, and the arrays of values and
first and second derivatives of finite products of matrix functions.

| Declaration | Result |
| --- | --- |
| `RationalRotations.rotationBlock`, `RationalRotations.rotationBlock_mem_unitaryGroup` | The rotation $\mathcal R(z)$, which is unitary |
| `RationalRotations.rotationBlock_factorization` | For $z\ne0$, $\mathcal R(z)$ is an open-cell representative times an upper triangular matrix |
| `RationalRotations.projectiveParameter_bijective` | The first-column ratio maps the open unit disk bijectively onto $\mathbb{C}$ |
| `RationalRotations.exists_polar_bruhat` | Every Bruhat parameter is attained at a disk parameter with radius in $(0,1\]$ and angle in $\[0,1)$ |
| `RationalRotations.jetProduct` | Values and first and second derivatives of an ordered product |

### The DyadicEvaluation library

[SchubertSandwich/DyadicEvaluation/](SchubertSandwich/DyadicEvaluation)
(namespace `DyadicEvaluation`, 70 files) computes rational approximations with
certified errors, in polynomial time: $\pi$ by Machin's formula, the
arctangent, sine and cosine by Taylor sums and angle doubling, phases, and the
values and first and second derivatives of products of rotation matrices, with
the propagation of errors through finite products.

| Declaration | Result |
| --- | --- |
| `DyadicEvaluation.piApprox_error`, `DyadicEvaluation.piDyadicApprox_error` | Approximations of $\pi$ with error at most $\tfrac{80}{3}4^{-m}$, and within $2^{-a}$ |
| `DyadicEvaluation.trigApprox_error` | Sine and cosine at rational points $q$ with $\lvert q\rvert\le8$, within $2^{-a}$ |
| `DyadicEvaluation.angularJetWords_error`, `DyadicEvaluation.angularJetWords_mem_FP` | $\sin2\pi\theta$, $\cos2\pi\theta$ and their first two derivatives at rational $\theta$ with $\lvert\theta\rvert\le1$, within $2^{-a}$, in polynomial time |
| `DyadicEvaluation.matrixJetProduct_close` | Errors through a finite product of matrix jets |
| `DyadicEvaluation.rotationProductWords_jet_error` | The rational words of a product of rotation factors approximate each value and first and second derivative of the exact product within $2^{-a}$ |

### The FlagVarieties library

[SchubertSandwich/FlagVarieties/](SchubertSandwich/FlagVarieties) (namespaces
`FlagVarieties`, `Schubert` and `SchubertIntersections`, 324 files) develops the complete flag scheme
$\mathrm{Fl}\_n$ over $\mathrm{Spec}\\,R$ for a commutative ring $R$, as the
scheme representing complete flags of locally free quotients of
$\mathcal{O}^n$, with the action of $\mathrm{GL}\_n$, its big-cell charts and
its properness; Schubert varieties as scheme-theoretic images of the orbit maps
of the Borel subgroup, and their boundaries; the Bruhat decomposition of
invertible matrices over a field, and Springer's multiplication rule
$(BwB)(Bs\_jB)=Bws\_jB$ when $\ell(ws\_j)=\ell(w)+1$; the combinatorics of
permutations: length as the number of inversions, adjacent transpositions and
reduced words, the strong Bruhat order with its covers and grading, covers
crossing a cut and two-box column steps; and divided differences on the
polynomial ring in $n$ variables, with their braid relations.

| Declaration | Result |
| --- | --- |
| `FlagVarieties.FlagScheme`, `FlagVarieties.FlagScheme.existsUnique_classify` | The flag scheme over $\mathrm{Spec}\\,R$, and its universal property |
| `FlagVarieties.FlagScheme.isProper_toSpec` | $\mathrm{Fl}\_n$ is proper over $\mathrm{Spec}\\,R$ |
| `FlagVarieties.schubertVariety`, `FlagVarieties.schubertBoundary` | $X\_w$, the closure of $BwB/B$, and its boundary |
| `FlagVarieties.Foundations.TypeA.exists_upper_perm_upper_of_det_ne_zero` | Every invertible matrix is a product of an upper triangular, a permutation and an upper triangular matrix |
| `Schubert.FinPermutation.length`, `Schubert.FinPermutation.StrongBruhatLT` | Length and the strong Bruhat order of permutations |
| `Schubert.FinPermutation.length_le_of_strongBruhatLE` | The Bruhat order is compatible with length |
| `Schubert.FinPermutation.MonkCover`, `Schubert.FinPermutation.ColumnPieriStep` | Covers $x\to xt\_{ab}$ with $a\le k\lt b$, and chains of two such covers with distinct left endpoints |
| `Schubert.adjacentDividedDifference_braid` | The braid relation for adjacent divided differences |

### The Permutations library

[SchubertSandwich/Permutations/](SchubertSandwich/Permutations) (namespaces
`FinitaryPerm`, `Schubert` and `SchubertIntersections`, 66 files) develops finitary permutations, those
generated by transpositions, and in particular the permutations of the
positive integers fixing all but finitely many points, into which every
symmetric group $S\_n$ embeds: one-line notation, longest elements and lengths
relative to them, inversion length, reduced words in adjacent transpositions
and their exchange and deletion properties, Boolean permutations, the Lehmer
code, descents, records and the numbers of non-records in suffixes, the
criterion for a transposition to raise the length by one, the numbers of cycles
of products of transpositions, and the weighted identity for chains of two
covers behind the two-box column Pieri rule.

| Declaration | Result |
| --- | --- |
| `FinitaryPerm`, `FinitaryPerm.finiteEquiv` | Finitary permutations, and $S\_n$ as the finitary permutations of the positive integers fixing every $j\gt n$ |
| `FinitaryPerm.length`, `FinitaryPerm.length_ofFinite` | Length as the number of inversions, which agrees with the length in $S\_n$ |
| `FinitaryPerm.exists_reducedWordIn` | A permutation fixing every $j\gt n$ has a reduced word in $s\_1,\ldots,s\_{n-1}$ |
| `FinitaryPerm.length_exchange_cover_iff` | For $q\lt r$, $\ell(wt\_{qr})=\ell(w)+1$ if and only if $w(q)\lt w(r)$ and no position between $q$ and $r$ has a value between $w(q)$ and $w(r)$ |
| `FinitaryPerm.lehmerCode_injective` | The Lehmer code determines the permutation |
| `Schubert.FinPermutation.twoCoverWeight_sum` | The weighted count of chains of two covers from $u$ to $w$ is $2$ if $w$ is a two-box column step from $u$, and $0$ otherwise |

### The SchubertPolynomials library

[SchubertSandwich/SchubertPolynomials/](SchubertSandwich/SchubertPolynomials)
(namespaces `SchubertPolynomial` and `FinitaryPerm`, 95 files) develops divided differences on
polynomials in the variables $x\_1,x\_2,\ldots$ over a commutative ring, and the
Schubert polynomials $\mathfrak S\_w$ of finitary permutations, defined by
divided differences of a staircase monomial: their stability, their divided
differences and degrees, and the fact that they form a basis of the polynomial
ring. It studies the structure constants $c^w\_{u,v}$ of their products:
Monk's rule, the two-box column Pieri rule, Macdonald's block-sum formula and
the products at spaced cuts, the coinvariant algebra, the symmetry under
conjugation by $w\_0$, the invariance under adding an initial fixed point, and
the expression of every structure constant as the number of positive minus the
number of negative divided-difference paths, which gives membership in
$\mathrm{GapP}$. It also proves that the forward stability of a product of two
Schubert polynomials is a paired suffix maximum, and describes its backward
stability.

| Declaration | Result |
| --- | --- |
| `SchubertPolynomial.schubert`, `SchubertPolynomial.divided_schubert` | $\mathfrak S\_w=\partial\_{w^{-1}w\_0}x^\delta$, and $\partial\_i\mathfrak S\_w$ is $\mathfrak S\_{ws\_i}$ at a descent and $0$ otherwise |
| `SchubertPolynomial.schubertBasis` | The Schubert polynomials form a basis of $R\[x\_1,x\_2,\ldots\]$ over every commutative ring $R$ |
| `SchubertPolynomial.structureCoefficients`, `SchubertPolynomial.structureConst` | The coefficients of $\mathfrak S\_u\mathfrak S\_v$ in the Schubert basis, and the integer structure constants $c^w\_{u,v}$ |
| `SchubertPolynomial.monk_expansion` | Monk's rule: $(x\_1+\cdots+x\_i)\mathfrak S\_u$ is the sum of $\mathfrak S\_{ut\_{qr}}$ over $q\le i\lt r$ with $\ell(ut\_{qr})=\ell(u)+1$ |
| `SchubertPolynomial.structureConst_column` | The two-box column Pieri rule: $c^w\_{u,\\,s\_{k-1}s\_k}$ is $1$ for a two-box column step and $0$ otherwise |
| `SchubertPolynomial.schubert_mul_of_disjoint_intervals` | Macdonald's block-sum formula: $\mathfrak S\_{uv}=\mathfrak S\_u\mathfrak S\_v$ when $u$ fixes every $j\gt m$ and $v$ fixes every $j\le m$ |
| `SchubertPolynomial.structureConst_conjugate_longest` | $c^w\_{u,v}=c^{w\_0ww\_0}\_{w\_0uw\_0,\\,w\_0vw\_0}$ in $S\_n$ |
| `SchubertPolynomial.structureConst_eq_signed_path_count` | Every structure constant is the number of positive minus the number of negative divided-difference paths |
| `SchubertPolynomial.productForwardStability_eq_suffixBound` | The forward stability of $\mathfrak S\_u\mathfrak S\_v$ is the paired suffix maximum |

### The AnalyticNullSets library

[SchubertSandwich/AnalyticNullSets/](SchubertSandwich/AnalyticNullSets)
(namespace `AnalyticNullSets`, 20 files) proves that the zero set of a
real-analytic function that is not identically zero on a connected open subset
of $\mathbb{R}^n$ is a Lebesgue null set, first in one variable, where it is
countable, and then by slicing; that a differentiable map from fewer real or
complex coordinates has a null image; that an entire function on matrix space
vanishing on the unitary group, or a polynomial in two matrices vanishing on
pairs of unitary matrices, vanishes identically, so that the unitary group is
Zariski dense in $\mathrm{GL}\_n(\mathbb{C})$, also for pairs of matrices; and
develops the binomial series of $\sqrt{1-x}$ in Banach algebras.

| Declaration | Result |
| --- | --- |
| `AnalyticNullSets.volume_zeroSet_of_isOpen` | The zero set of a nonzero real-analytic function on a connected open set is null |
| `AnalyticNullSets.volume_zeroSet`, `AnalyticNullSets.countable_zeroSet` | The one-variable case |
| `AnalyticNullSets.volume_image_of_card_lt` | A differentiable map from fewer real or complex coordinates has a null image |
| `AnalyticNullSets.entire_zero_on_unitary`, `AnalyticNullSets.polynomial_eq_zero_on_unitary_pair` | Entire functions vanishing on the unitary group, and polynomials vanishing on unitary pairs, vanish |
| `AnalyticNullSets.binomialSqrt` | The binomial series of $\sqrt{1-x}$ |

### The PolynomialSystems library

[SchubertSandwich/PolynomialSystems/](SchubertSandwich/PolynomialSystems)
(namespaces `PolynomialSystems` and `RealAlgebraicSets`, 251 files) bounds the simple roots of square
systems of polynomial equations: the number of common zeros of an ideal is at
most the dimension of its quotient algebra, a generic diagonal perturbation of
a system of degree at most $D$ in $d$ variables has a quotient of dimension at
most $D^d$, and simple roots persist under small perturbations, so that a
square complex or real system of degree at most $D$ has at most $D^d$ simple
roots. It also develops the algebra of real quantifier elimination:
homogenization, resultants of square systems and their factorization into
linear forms at the roots, certificates for the absence of zeros at infinity,
deformations whose critical points sample every connected component of a set
defined by sign conditions, Sturm sequences, Thom encodings and sign moments,
bounds on the degrees and coefficient sizes of all these constructions, and the
statement and binary encoding of Renegar's quantifier elimination in one free
real variable.

| Declaration | Result |
| --- | --- |
| `PolynomialSystems.IsSimpleRoot` | Simple roots: zeros with invertible Jacobian |
| `PolynomialSystems.simple_roots_finite_card_le`, `PolynomialSystems.real_simple_roots_finite_card_le` | A square complex or real system of degree at most $D$ has at most $D^d$ simple roots |
| `PolynomialSystems.card_zeroLocus_le_finrank` | The number of common zeros is at most the dimension of the quotient algebra |
| `PolynomialSystems.finrank_perturbation_quotient_le` | A generic diagonal perturbation has a quotient of dimension at most $D^d$ |
| `PolynomialSystems.IsSimpleRoot.eventually_perturbed_zero` | Simple roots persist under small perturbations |
| `PolynomialSystems.affineResultant_zero_of_common_root` | The affine resultant of a square system vanishes at a common zero |
| `PolynomialSystems.card_positive_roots_lt_support` | A nonzero real polynomial has fewer distinct positive roots than nonzero coefficients |
| `PolynomialSystems.RenegarQuantifierElimination` | The statement of Renegar's bounds for quantifier elimination in one free real variable |

### The RealAlgebraicSets library

[SchubertSandwich/RealAlgebraicSets/](SchubertSandwich/RealAlgebraicSets)
(namespaces `RealAlgebraicSets` and `PolynomialSystems`, 243 files) studies
the topology of real algebraic and semialgebraic sets. It proves Milnor's bound
on the number of connected components of the common zero set of real
polynomials, with its consequences for sets defined by equations and weak
inequalities, their continuous images and finite unions; the roadmap bound,
that two points of a connected component of a real algebraic set in the unit
ball are joined in the component by a piecewise smooth path of length singly
exponential in the degree and the dimension; quantifier elimination for
polynomial formulas over real closed fields in which every irreducible
polynomial has degree at most two, among them $\mathbb{R}$, with semialgebraic
curve selection, standard parts in real closed extensions and definable
connected components; and Renegar's quantitative quantifier elimination for
formulas in one free real variable with a bounded number of quantifier blocks.

| Declaration | Result |
| --- | --- |
| `RealAlgebraicSets.componentCount_le_milnor` | Milnor's bound: the common zero set of polynomials of degree at most $k\ge1$ in $N$ variables has at most $k(2k-1)^{N-1}$ connected components |
| `RealAlgebraicSets.image_weakZeroSet_componentCount_le` | A continuous image of the set defined by equations and $r$ weak inequalities of degree at most $D\ge2$ in $N$ variables has at most $(2D)^{N+r}$ components |
| `RealAlgebraicSets.ComponentPathLength`, `RealAlgebraicSets.componentPathLength` | The roadmap bound: two points of a component of the zero set of a polynomial of degree at most $D$ in $k$ variables, contained in the unit ball, are joined in it by a piecewise smooth path of length at most $2^{(\max(2,D)\max(2,k))^c}$ for an absolute constant $c$ |
| `PolynomialSystems.OrderedPolynomialFormula.holds_eliminate` | Over these real closed fields, every first-order polynomial formula is equivalent to a quantifier-free one |
| `RealAlgebraicSets.exists_finite_definable_component_cover` | A definable set is the union of finitely many distinct definable connected components |
| `PolynomialSystems.renegarQuantifierElimination` | Renegar's quantifier elimination: for a bounded number of blocks, an equivalent disjunctive normal form in univariate integer sign tests, whose number and degrees are at most $F=2^{s^c}$ and whose coefficient widths are at most $(W+1)F$, where $s$ bounds the size of the formula and the degrees and $W$ is the coefficient width |

### The SchubertIntersections library

[SchubertSandwich/SchubertIntersections/](SchubertSandwich/SchubertIntersections)
(namespace `SchubertIntersections`, 203 files) develops intersections of
translated Schubert varieties in the complex flag variety: Schubert cells in
coordinates, their incidence with pairs of invertible matrices and its
properness, the exceptional locus of pairs as the zero set of a nonzero
polynomial in the matrix entries, and the type $A$ Schubert structure
constants as generic intersection counts. For balanced lengths, generic
translates meet only in the open cells, transversally, in a number of points
independent of the translates, and the pairs at which this holds form a
path-connected set. The library proves Monk's rule for these counts, the
formula for the coefficient of a product of simple reflections at separated
positions as a number of crossing chains, the symmetry of the coefficients and
their equality with the structure constants of Schubert polynomials, and
describes complete flags by unitary frames, unique up to a diagonal unitary
matrix.

| Declaration | Result |
| --- | --- |
| `SchubertIntersections.schubertCoefficient`, `SchubertIntersections.schubertCoefficient_spec` | $c^w\_{u,v}$, zero unless $\ell(w)=\ell(u)+\ell(v)$, and the generic count off the zero set of a nonzero polynomial |
| `SchubertIntersections.schubertCoefficient_eq_structureConst` | The intersection count equals the structure constant of Schubert polynomials |
| `SchubertIntersections.intersectionCount_spec` | Generic intersections are finite, in the open cells, and transverse |
| `SchubertIntersections.isPathConnected_goodParameters` | The generic pairs form a path-connected set |
| `SchubertIntersections.schubertCoefficient_comm` | $c^w\_{u,v}=c^w\_{v,u}$ |
| `SchubertIntersections.monkRule_spec` | Monk's rule, and the coefficient of a product of separated simple reflections as a count of crossing chains |
| `SchubertIntersections.existsUnique_diagonal_frame` | Two unitary frames of a flag differ by a unique diagonal unitary matrix |

### The CompactIncidence library

[SchubertSandwich/CompactIncidence/](SchubertSandwich/CompactIncidence)
(namespace `CompactIncidence`, 117 files) parametrizes Schubert varieties by
products of unitary disk rotations along reduced words, and studies the
resulting compact incidence maps into pairs of unitary matrices. It proves
Springer's multiplication rule for the rotations and the description of
Schubert varieties by Bott–Samelson images; constructs normalized Haar measure
on $U(n)$ and shows that the unitary pairs in a proper Zariski-closed subset of
$\mathrm{GL}\_n(\mathbb{C})^2$ form a null set; and establishes the smoothness
of the incidence maps and global bounds on their first and second derivatives,
the uniqueness of disk coordinates on the open cells, the almost-everywhere
count of their regular fibers by the generic intersection count, and the chart
of unitary matrices with positive definite Hermitian real part by their
Hermitian imaginary part.

| Declaration | Result |
| --- | --- |
| `CompactIncidence.wordCoordinates_spec` | Closed disk words of a reduced word cover its Schubert variety, land in the open cell for nonzero parameters, and have unique polar coordinates in the interior |
| `CompactIncidence.bottSamelsonImages_spec` | The Bott–Samelson image of a reduced word is its Schubert variety, and is the image of the closed disk word |
| `CompactIncidence.springerMultiplication_spec` | $(BwB)(Bs\_jB)=Bws\_jB$ when $\ell(ws\_j)=\ell(w)+1$, and a rotation with nonzero parameter lies in $Bs\_jB$ |
| `CompactIncidence.measure_unitaryPair_zariskiLocus` | For every left-invariant s-finite measure on $U(n)\times U(n)$, the pairs in a proper Zariski-closed subset of $\mathrm{GL}\_n(\mathbb{C})^2$ form a null set |
| `CompactIncidence.incidencePar_spec` | The parametrization of the incidence space is surjective and injective on the interior |
| `CompactIncidence.compactEvaluation_spec` | The evaluation map is smooth, and for Haar-almost every pair its fiber consists of $c^w\_{u,v}$ interior regular points |
| `CompactIncidence.compactDerivativeBounds_spec` | The first and second derivatives are bounded by $10^6(2n^2)^2$ everywhere |
| `CompactIncidence.evIm_genericFiberCount_spec` | For almost every $t$ in the target box, the fiber over $t$ in the Hermitian chart has $c^w\_{u,v}$ points, and Haar measure has a smooth positive density in the chart |

### The CubeCovers library

[SchubertSandwich/CubeCovers/](SchubertSandwich/CubeCovers) (namespace
`CubeCovers`, 23 files) develops certified affine approximations of smooth
maps on cubes: Taylor enclosures from approximate values and derivatives at the
center, the certification of a unique preimage by a Newton contraction, outer
boxes and inner cores, finite lists of slabs, each cutting one coordinate to a
short interval, that cover the points of an outer set outside its inner core,
grids of cubes, bounds for finite event counts on closures, the number of
pairs recovered by a decoder from short descriptions, and counts of accepted
bitstrings.

| Declaration | Result |
| --- | --- |
| `CubeCovers.norm_affine_error_le` | The affine enclosure error from certified center data |
| `CubeCovers.exists_unique_preimage_of_inner` | A target in the inner core has exactly one preimage in the cube, in its interior |
| `CubeCovers.discrepancySlabList_covers`, `CubeCovers.discrepancySlabList_width` | Slabs whose pivot intervals have width at most $8d(K+1)^2h^{3/2}$ cover the points of the outer set outside the inner core |
| `CubeCovers.eventCount_bounds_on_closure` | Bounds on counts of open and closed events extend from a set to its closure |
| `CubeCovers.sum_card_le_card_of_decoder`, `CubeCovers.gap_average_le_of_decoder` | At most $2^b$ pairs are recovered by a decoder from $b$ bits, so with at least $b+s$ seed bits their average number per seed is at most $2^{-s}$ |
| `CubeCovers.acceptedBits`, `CubeCovers.card_acceptedBits_gap` | Accepted bitstrings, and the count of a difference of nested predicates |

### The ConditionalCounting library

[SchubertSandwich/ConditionalCounting/](SchubertSandwich/ConditionalCounting)
(namespace `ConditionalCounting`, 8 files) develops the local geometry of
exact fiber counts: linear maps that send some unit vector to a short vector,
the compactness of the set of exceptional values formed by the images of the
boundary and of the points where the derivative is nearly singular, inverse
bounds away from these points, the local constancy of the number of solutions
of a parametrized equation selected by a continuous marker, axis-parallel
cubes, and the polynomial-time serialization of integer vectors.

| Declaration | Result |
| --- | --- |
| `ConditionalCounting.NearSingular`, `ConditionalCounting.nearSingular_iff_le_minimum` | Some unit vector is sent to norm at most $\tau$, equivalently the minimum of $\lVert Av\rVert$ on the unit sphere is at most $\tau$ |
| `ConditionalCounting.exists_equiv_of_not_nearSingular` | If $\tau\gt0$ and $A$ is not nearly singular at $\tau$, then $A$ is invertible with $\lVert A^{-1}\rVert\le1/\tau$ |
| `ConditionalCounting.NearSingular.adjoint` | The adjoint of a nearly singular operator is nearly singular |
| `ConditionalCounting.exceptionalValues`, `ConditionalCounting.isCompact_exceptionalValues` | The exceptional values of a $C^1$ map with compact source and boundary form a compact set |
| `ConditionalCounting.isLocallyConstant_selectedFiberCard` | The number of selected solutions is locally constant in the parameter |
| `ConditionalCounting.nonnegativeIntVectorEncode_mem_FP` | Nonnegative integer vectors in fixed-width words are serialized in polynomial time |

### The RelativizedClasses library

[SchubertSandwich/RelativizedClasses/](SchubertSandwich/RelativizedClasses)
(namespace `RelativizedClasses`, 258 files) defines counting classes over
complexitylib's polynomial-time classes: $\\#\mathrm{P}$ as counts of accepted
witnesses of polynomial length, with zero padding, $\mathrm{GapP}$ and
$\oplus\mathrm{P}$; polynomial-time metric reductions, which make one exact
query, and adaptive reductions, with their composition and the associated
hardness and completeness; computations relative to an oracle language with
adaptive query transcripts and their one-query versions, deterministic
machines with a membership oracle for a set of natural numbers, and
multitape oracle machines with advice that print an output within a step
bound, with their composition, iteration and running times; randomized
exact counting $\mathrm{BP}\cdot\\#\mathrm{P}$ and counting with advice
$\\#\mathrm{P}/\mathrm{poly}$; $\mathrm{NP}$ certificates and deterministic
computation tableaux; Zimand's circuit hardness hypothesis, the separation
$\mathrm{PSPACE}\ne\mathrm{EXP}$ that it gives, and a $\mathrm{PSPACE}$-complete
language of circuit orbits; and log-space-uniform
families of parallel bit computations, with Borodin's simulation, which
computes any output bit in workspace polynomial in the depth and the length of
the addresses in the description.

| Declaration | Result |
| --- | --- |
| `RelativizedClasses.SharpP`, `RelativizedClasses.witnessCount_zeroPadding` | $\\#\mathrm{P}$, and zero padding of witnesses |
| `RelativizedClasses.GapP`, `RelativizedClasses.ParityP` | Differences of two $\\#\mathrm{P}$ functions, and $\oplus\mathrm{P}$ |
| `RelativizedClasses.MetricReduction`, `RelativizedClasses.MetricReduces.trans`, `RelativizedClasses.MetricSharpPComplete` | Metric reductions, by one polynomial-time query and polynomial-time postprocessing of the exact answer; their transitivity; and $\\#\mathrm{P}$-completeness under them |
| `RelativizedClasses.BPSharpP`, `RelativizedClasses.mem_BPSharpP_of_seedCounts` | $\mathrm{BP}\cdot\\#\mathrm{P}$, and membership from seed counts |
| `RelativizedClasses.SharpPPoly`, `RelativizedClasses.mem_SharpPPoly_of_goodSeeds` | $\\#\mathrm{P}/\mathrm{poly}$, and membership from a common good seed |
| `RelativizedClasses.ZimandCircuit` | Zimand's hypothesis: a language in $\mathrm{E}$ needing oracle circuits of size $2^{k/c}$ with membership gates for a $\mathrm{PSPACE}$-complete language, at every large input length $k$ |
| `RelativizedClasses.pspace_ne_exp_of_zimandCircuit` | $\mathrm{PSPACE}\ne\mathrm{EXP}$ under Zimand's hypothesis |
| `RelativizedClasses.TimedOracleMachine`, `RelativizedClasses.TimedOracleMachine.PrintsAt` | Oracle machines with advice, and printing an output in a given number of steps |
| `RelativizedClasses.LogSpaceUniform`, `RelativizedClasses.borodinIndexedSimulation` | Log-space uniformity, and Borodin's simulation of uniform circuits in small workspace |

### The AlgebraicAlgorithms library

[SchubertSandwich/AlgebraicAlgorithms/](SchubertSandwich/AlgebraicAlgorithms)
(namespaces `RelativizedClasses`, `PolynomialSystems` and `Schubert`, 1499
files)
implements algorithms of real algebraic computation by log-space-uniform
families of Boolean circuits, with their compact descriptions and correctness
proofs: integer arithmetic on binary words, including iterated sums and
products and division; exact rational and complex arithmetic; determinants and
characteristic polynomials by Berkowitz's algorithm; dense polynomial
arithmetic, Taylor shifts, derivatives and greatest common divisors;
resultants; Sturm sequences, Tarski queries and the determination of the sign
conditions realized by a family of polynomials; Neff's approximation of the
real roots of an integer polynomial by contour integrals and balanced
splittings, one approximation for each distinct real root; and a uniform parallel form of Renegar's quantifier elimination.

| Declaration | Result |
| --- | --- |
| `RelativizedClasses.neffUniformRealRootApproximation` | Neff's theorem: circuits with compact layer descriptions, whose depth and the logarithm of whose size are polynomial in the logarithms of the degree, the coefficient width and the precision $\mu$, approximate each distinct real root within $2^{-\mu}$; there are at most as many approximations as the degree |
| `RelativizedClasses.neffIndexedRealRootApproximation` | Each bit of the real-root approximations is computed in workspace polynomial in these logarithms |
| `Schubert.RenegarUniformQuantifierElimination`, `Schubert.renegarUniformQuantifierElimination` | Renegar's quantifier elimination by a log-space-uniform circuit family, of depth polynomial and width exponential in the size of the formula and the logarithm of the coefficient width |

### The RangeAvoidance library

[SchubertSandwich/RangeAvoidance/](SchubertSandwich/RangeAvoidance) (namespace
`RangeAvoidance`, 44 files) proves the range-avoidance construction of Chen,
Hirahara, Li and Ren for a polynomial-time family of maps
$C\colon\lbrace0,1\rbrace^m\to\lbrace0,1\rbrace^{m+1}$: the iterated map, the
postorder computation over a complete binary tree of least preimages, its
unique first-failure record, the reverse walk to an output outside the range
of $C$, the language of refutations of a record, which is in NP, and the
polynomial-time extraction of the omitted output from the valid record.

| Declaration | Result |
| --- | --- |
| `RangeAvoidance.uniformIteratedMap`, `RangeAvoidance.doublingMap_spec` | The iterated map $D$, computed in polynomial time |
| `RangeAvoidance.postorderFailure_spec` | The postorder failure record: its uniqueness and its NP language of refutations |
| `RangeAvoidance.reverseWalk_spec` | The reverse walk, the combined record and the omitted output |
| `RangeAvoidance.existsUnique_combinedRecord` | Exactly one combined record is valid |
| `RangeAvoidance.combinedInvalidLanguage_mem_NP` | The refutations of combined records form an NP language |
| `RangeAvoidance.uniformOmittedOutput_pair_omitted` | The extracted output is not in the range of $C$ |

### The Permanents library

[SchubertSandwich/Permanents/](SchubertSandwich/Permanents) (namespace
`Permanents`, 301 files) studies the complexity of the permanent: the
permanent of zero-one matrices and their encodings, its membership in
$\\#\mathrm{P}$, the parsimonious Cook–Levin theorem that turns every function
in $\\#\mathrm{P}$ into the number of satisfying assignments of a CNF formula,
or of a $3$-CNF formula, computed in polynomial time, Valiant's gadgets for the
signed permanent, and Valiant's theorem that the zero-one permanent is
$\\#\mathrm{P}$-complete under polynomial-time metric reductions, where each
signed permanent is decoded from a single zero-one permanent modulo a power of
two. It also develops exactly-one constraints and constraint multigraphs,
orientations of bipartite graphs with prescribed indegrees, interval
allocations and interval matrices.

| Declaration | Result |
| --- | --- |
| `Permanents.permanent01`, `Permanents.perm01`, `Permanents.perm01_mem_SharpP` | The zero-one permanent, as a function of bitstrings, in $\\#\mathrm{P}$ |
| `Permanents.sharpP_parsimonious_formula`, `Permanents.sharpP_parsimonious_threeCNF` | Parsimonious Cook–Levin: every function in $\\#\mathrm{P}$ counts the satisfying assignments of polynomial-time CNF, and $3$-CNF, formulas |
| `Permanents.signedPermanent_metric_hard` | The signed permanent is $\\#\mathrm{P}$-hard under metric reductions |
| `Permanents.signedPermanentMetricReduction` | The signed permanent reduces to one exact zero-one permanent query |
| `Permanents.perm01_metric_complete` | Valiant's theorem: the zero-one permanent is $\\#\mathrm{P}$-complete under metric reductions |
| `Permanents.intervalMatrix_spec` | Interval matrices, and the permanent as the number of perfect matchings |
| `Permanents.AllocationIntervals.permanent_eq` | For $2S$ labeled jobs with allowed intervals of sites $1,\ldots,S$, the permanent of the labeled allocation matrix is $2^S$ times the number of allocations with two jobs at each site |

### The StrongHardness library

[SchubertSandwich/StrongHardness/](SchubertSandwich/StrongHardness) (namespace
`StrongHardness`, 20 files) states Korten and Santhanam's strong hardness
hypothesis $\mathsf{SH}(\mathrm{NP},1)$ for deterministic printers and
printers with a $\mathrm{SAT}$ oracle and advice, derives its case for the
polynomial clocks $(L+1)^K$, and proves the tools for recovering a word from a
short description: the prime isolation lemma of Buhrman, Fortnow and Laplante,
and a machine with a $\mathrm{SAT}$ oracle that recovers the unique certified
word in a residue class, one $\mathrm{NP}$ query per bit.

| Declaration | Result |
| --- | --- |
| `StrongHardness.StrongHardnessNP`, `StrongHardness.HardnessBounds`, `StrongHardness.HardForSATPrinters` | $\mathsf{SH}(\mathrm{NP},1)$, the admissible clocks and output lengths, and hardness against $\mathrm{SAT}$-oracle printers with advice |
| `StrongHardness.StrongHardnessNP.polynomialWords` | Hard words for every polynomial clock $(L+1)^K$, with exponents independent of $K$ |
| `StrongHardness.exists_isolating_prime` | Prime isolation: for a set $S$ of integers below $2^L$ and $a\in S$, some prime $p\le4\lvert S\rvert L^2$ has $x\equiv a\pmod p$ only for $x=a$ in $S$ |
| `StrongHardness.exists_isolatingDecoder` | A fixed $\mathrm{SAT}$-oracle machine prints the unique certified word of length $L$ in a residue class from the advice $(n,p,a\bmod p)$, in time polynomial in $L$ |

SchubertPolynomials, LinearProgramming and RelativizedClasses are at version
0.2.0 and each of the other sixteen general libraries at version 0.1.0. Each imports only Mathlib, Tau Ceti, the
vendored complexitylib files and the libraries it builds on.
[LIBRARY_MANIFEST.json](LIBRARY_MANIFEST.json) records their folders, their
namespaces and the SHA-256 hash of every file.

### The paper

[SchubertSandwich/Paper/](SchubertSandwich/Paper) (namespace `Sandwich`, 733
files) contains every result of the paper, as described above. Its files cover
the input encoding and the function $\mathrm{Schubert}$, with its membership
in $\mathrm{GapP}$; the reductions of Section 2 from $\\#\mathrm{SAT}$ to
single-cycle Pieri inputs and from the zero-one permanent to Monk inputs; the
Schubert evaluation map and its bounds in Section 3; the certified cubes, the
witness sets and the pointwise bounds of Section 4; the short descriptions of
discrepancy pairs, the expected gap, the sandwich theorem and exact counting
with one $\mathrm{NP}$ query in Section 5; and the conditional membership in
$\\#\mathrm{P}$ of Section 6 and Appendix A. The general geometric, algebraic and
complexity-theoretic results that the paper uses are proved in the libraries.

## Build and verify

Install [Lean and Lake through elan](https://lean-lang.org/install/) and
[Python 3](https://www.python.org/downloads/). Git must also be available.
The `lean-toolchain` file selects Lean 4.35.0-rc3 automatically, and
`lake-manifest.json` pins Mathlib, Tau Ceti and their public dependencies.

From the repository directory, run:

```text
lake exe cache get
python build.py --jobs 3
lake env lean SchubertSandwich/Paper/Audit.lean
```

On Windows, `py -3` can replace `python`; a short project path is recommended.
The first setup requires internet access and space for Lean and Mathlib.
The first command downloads public dependency caches. The Python helper first
has Lake build the Tau Ceti modules used here and the vendored complexitylib
files, then recompiles all **4366 local Lean modules** in dependency order, and
exits with a nonzero status if a module fails. With 6 jobs the full build
took about 5½ hours on a laptop; 3 jobs use less memory and take longer.

To resume an interrupted build, or to check that every module was compiled
from the current sources:

```text
python build.py --jobs 3 --resume
python build.py --check
```

A standard `lake build` target is also configured.

The audit prints the transitive axiom dependencies of every declaration listed
in [docs/STATEMENTS.md](docs/STATEMENTS.md), 852 declarations in all.
The expected axioms are only `propext`, `Classical.choice`, and `Quot.sound`.
Zimand's hypothesis and $\mathsf{SH}(\mathrm{NP},1)$ are not axioms: they are
hypotheses of Theorem 1.9 and of Propositions 6.7 and A.1, stated as `Prop`s.

Recorded checks:

- [provenance/BUILD_CHECK.json](provenance/BUILD_CHECK.json)
- [provenance/ENDPOINT_AUDIT.txt](provenance/ENDPOINT_AUDIT.txt)

To check the distributed snapshot's hashes, the local import completeness and
the vendored files against their upstream hashes:

```text
python verify_bundle.py
```

`SHA256SUMS.json` describes this release snapshot. Intentional edits require
updating the hash inventory before that integrity check can pass again.

## Source layout

- `SchubertSandwich/<Library>/`: the nineteen general libraries described
  above, one folder each.
- `SchubertSandwich/Paper/`: the paper. The main results are in
  `SATCountingMetric.lean` (Theorem 1.1), `SATParityReduction.lean`
  (Corollary 1.2), `ExactCountingHardness.lean` (Theorem 1.3),
  `Sandwich.lean` (Theorem 1.4), `CountingConsequences.lean`
  ($\mathrm{BP}\cdot\\#\mathrm{P}$ and Remark 5.8), `OracleCounting.lean`
  (Theorem 1.7), `ThresholdNP.lean` (Corollary 1.8) and
  `ConditionalCountingTheorem.lean` (Theorem 1.9). Supporting files are grouped
  by name: those beginning with Pieri, Interval and Restricted serve Section 2,
  Dyadic the evaluations of Section 3, Compression the decoder and the seed map
  of Section 5, Conditional, with the folders `ConditionalBox/`,
  `ConditionalDecoder/` and `TargetPrefix/`, Section 6, and Shnp Appendix A.
- `SchubertSandwich/Paper/Main.lean`: imports every result of the paper.
- `SchubertSandwich/Paper/Audit.lean`: the audit described above.
- `vendor/complexitylib/`: 229 vendored source files of complexitylib, with
  their upstream records in `UPSTREAM_SOURCES.json`.
- `LIBRARY_MANIFEST.json`: the version, folders and file hashes of the general
  libraries.
- `docs/STATEMENTS.md`: the statements of the paper and their Lean
  counterparts.
- `provenance/`: source inventory and verification records.

## Attribution and licensing

This repository is licensed under the [Apache License 2.0](LICENSE).
Redistributions must retain the [NOTICE](NOTICE) file. If you use or adapt
this code, please cite this repository; citation metadata is in
[CITATION.cff](CITATION.cff).

The 229 files in [vendor/complexitylib/](vendor/complexitylib) are unmodified
sources of [complexitylib](https://github.com/SamuelSchlesinger/complexitylib),
under the **Apache License 2.0**, the license of this repository: 142 files
from commit d29dc5d8d97de36b7425ded7fd046931a4b6d9fb, and 87 files from commit
1d31cd7627ebca5290ae808c15ed74a49d227baa of its dev branch, which contains the
Cook–Levin theorem. Their upstream copyright notices are retained, the
upstream license is in
[vendor/complexitylib/LICENSE](vendor/complexitylib/LICENSE), and
[vendor/complexitylib/UPSTREAM_SOURCES.json](vendor/complexitylib/UPSTREAM_SOURCES.json)
records each file with its upstream commit and SHA-256 hash.

Mathlib, Tau Ceti and their dependencies are downloaded by Lake at pinned
revisions and keep their own licenses; see
[THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
