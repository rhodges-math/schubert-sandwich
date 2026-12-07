import SchubertSandwich.RealAlgebraicSets.AlgebraicZeroSets

/-! # Short paths in components of real algebraic sets

The path input to Lemma 6.14. Basu, Pollack and Roy construct a roadmap of a bounded real
algebraic set
(Algorithms in Real Algebraic Geometry, 2nd ed., Section 15.2, Proposition 15.7 and Algorithm 15.3).
Two points of one connected component are therefore joined inside it by a path through
boundedly many curve segments, and the length of each segment is bounded by counting
level crossings.
-/

namespace RealAlgebraicSets

open scoped ENNReal

variable {k : ℕ}

/-- A continuous path in a set, with bounded Euclidean length and finitely many continuously
differentiable pieces. -/
structure BoundedSmoothPath (S : Set (EuclideanSpace ℝ (Fin k)))
    (start finish : EuclideanSpace ℝ (Fin k)) (bound : ℕ) where
  /-- The path, with domain restricted to the unit interval in the conditions below. -/
  path : ℝ → EuclideanSpace ℝ (Fin k)
  continuousOn : ContinuousOn path (Set.Icc 0 1)
  mapsTo : Set.MapsTo path (Set.Icc 0 1) S
  atZero : path 0 = start
  atOne : path 1 = finish
  length_le : eVariationOn path (Set.Icc 0 1) ≤ (bound : ℝ≥0∞)
  /-- Number of consecutive smooth pieces. -/
  pieces : ℕ
  /-- Endpoints of the consecutive pieces, in increasing order. -/
  knots : Fin (pieces + 1) → ℝ
  knots_strictMono : StrictMono knots
  firstKnot : knots 0 = 0
  lastKnot : knots (Fin.last pieces) = 1
  smooth_on_piece : ∀ i : Fin pieces,
    ContDiffOn ℝ 1 path (Set.Ioo (knots i.castSucc) (knots i.succ))

/-- A singly exponential bound in the degree and the dimension. It dominates the size bounds of the
classical roadmap and is closed under the recursion on the dimension. -/
def roadmapPathBound (dimension degree constant : ℕ) : ℕ :=
  2 ^ ((max 2 degree * max 2 dimension) ^ constant)

/-- Two points of a connected component, contained in the Euclidean unit ball, of the real zero
set of one polynomial of degree at most `degree` in `k` variables are joined inside the component
by a piecewise smooth path of length at most `roadmapPathBound k degree constant`,
for one constant. -/
def ComponentPathLength : Prop :=
  ∃ constant : ℕ, ∀ (k degree : ℕ) (p : MvPolynomial (Fin k) ℝ),
    p.totalDegree ≤ degree →
    ∀ (start finish : EuclideanSpace ℝ (Fin k)),
      start ∈ algebraicZeroSet p →
      finish ∈ connectedComponentIn (algebraicZeroSet p) start →
      connectedComponentIn (algebraicZeroSet p) start ⊆ Metric.closedBall 0 1 →
      Nonempty (BoundedSmoothPath (connectedComponentIn (algebraicZeroSet p) start)
        start finish (roadmapPathBound k degree constant))

end RealAlgebraicSets
