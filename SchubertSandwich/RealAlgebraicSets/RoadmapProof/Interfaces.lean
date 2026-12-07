import SchubertSandwich.RealAlgebraicSets.Roadmaps.CoordinateRealCurvePieces
import SchubertSandwich.RealAlgebraicSets.RoadmapProof.Statement

/-! # Interfaces of the classical roadmap proof of `ComponentPathLength`

The proof follows Basu, Pollack and Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed.,
Section 15.2.
It is split into three layers that communicate only through the statements below.

* **Assembly** (`RoadmapArcs` implies `ComponentPathLength`): a roadmap made of coordinate arcs
gives
  a short piecewise smooth path, via the sphere lift for unbounded sets.
* **Recursion** (`CurveSegments` implies `RoadmapArcs`): Proposition 15.7 with Lemmas 15.8 and 15.9,
  by recursion on the dimension, slicing at distinguished values.
* **Curve segments** (`CurveSegments`): the distinguished curves of Algorithm 15.2 (properties CS1
and
  CS2), together with the pseudo-critical heights of Proposition 15.4.
-/

namespace RealAlgebraicSets.RoadmapProof

open Set Polynomial

/-- An arc in `ℝ^k`: a continuous map on a closed parameter interval whose every coordinate
satisfies a
nonzero bivariate polynomial equation with the parameter, of degree at most `D` in each variable.
A degenerate interval gives a single point. -/
structure CoordinateArc (k D : ℕ) where
  /-- The lower endpoint of the parameter interval. -/
  lo : ℝ
  /-- The upper endpoint of the parameter interval. -/
  hi : ℝ
  le : lo ≤ hi
  /-- The parameterized arc in Euclidean space. -/
  path : ℝ → EuclideanSpace ℝ (Fin k)
  continuousOn : ContinuousOn path (Icc lo hi)
  /-- The bivariate polynomial equation for each coordinate of the arc. -/
  eqn : Fin k → Polynomial (Polynomial ℝ)
  eqn_ne : ∀ i, eqn i ≠ 0
  eqn_degree : ∀ i, (eqn i).natDegree ≤ D ∧ (Bivariate.swap (eqn i)).natDegree ≤ D
  root : ∀ t ∈ Icc lo hi, ∀ i, (eqn i).evalEval t (path t i) = 0

/-- The image of an arc. -/
def CoordinateArc.image {k D : ℕ} (γ : CoordinateArc k D) : Set (EuclideanSpace ℝ (Fin k)) :=
  γ.path '' Icc γ.lo γ.hi

/-- The roadmap theorem in the form used (Proposition 15.7 with the size and degree bounds of
Algorithm 15.3): a bounded real algebraic set has, for every finite set `A` of its points,
a family of
coordinate arcs in the set whose union contains `A` and meets every connected component in a
nonempty
connected set. The number of arcs is at most `(card A + 1) * roadmapPathBound k d c` and their
degree at
most `roadmapPathBound k d c`, for one constant `c`. -/
def RoadmapArcs : Prop :=
  ∃ constant : ℕ, ∀ (k d : ℕ) (p : MvPolynomial (Fin k) ℝ), p.totalDegree ≤ d →
    Bornology.IsBounded (algebraicZeroSet p) →
    ∀ A : Finset (EuclideanSpace ℝ (Fin k)), (A : Set (EuclideanSpace ℝ (Fin k))) ⊆
      algebraicZeroSet p →
    ∃ (m : ℕ) (arcs : Fin m → CoordinateArc k (roadmapPathBound k d constant)),
      m ≤ (A.card + 1) * roadmapPathBound k d constant ∧
      (∀ j, (arcs j).image ⊆ algebraicZeroSet p) ∧
      (A : Set (EuclideanSpace ℝ (Fin k))) ⊆ ⋃ j, (arcs j).image ∧
      ∀ x ∈ algebraicZeroSet p,
        IsConnected (connectedComponentIn (algebraicZeroSet p) x ∩ ⋃ j, (arcs j).image)

/-- The fiber of a set of points of `ℝ^(k+1)` over a value of the first coordinate. -/
def firstFiber {k : ℕ} (S : Set (EuclideanSpace ℝ (Fin (k + 1)))) (s : ℝ) :
    Set (EuclideanSpace ℝ (Fin (k + 1))) :=
  S ∩ {x | x 0 = s}

/-- The part of a set of points of `ℝ^(k+1)` whose first coordinate lies in a closed interval. -/
def firstBand {k : ℕ} (S : Set (EuclideanSpace ℝ (Fin (k + 1)))) (a b : ℝ) :
    Set (EuclideanSpace ℝ (Fin (k + 1))) :=
  S ∩ {x | x 0 ∈ Icc a b}

/-- The distinguished curves over the first coordinate (Algorithm 15.2, properties CS1 and CS2)
together
with the pseudo-critical heights of Proposition 15.4, for a bounded real algebraic set in `ℝ^(k+1)`.

* `H` is a finite set of exceptional heights of the first coordinate.
* Each curve is parametrized by the first coordinate over a nondegenerate closed interval whose
interior
  avoids `H`, and lies in the set.
* CS1: over every height outside `H`, the curves meet every connected component of the fiber.
* Proposition 15.4: if a closed band of heights contains at most one exceptional height `c`, every
  connected component of the band meets the level `c` in a connected component of that level. -/
def CurveSegments : Prop :=
  ∃ constant : ℕ, ∀ (k d : ℕ) (p : MvPolynomial (Fin (k + 1)) ℝ), p.totalDegree ≤ d →
    Bornology.IsBounded (algebraicZeroSet p) →
    let V := algebraicZeroSet p
    let B := roadmapPathBound (k + 1) d constant
    ∃ (H : Finset ℝ) (m : ℕ) (curves : Fin m → CoordinateArc (k + 1) B),
      H.card ≤ B ∧ m ≤ B ∧
      (∀ j, (curves j).lo < (curves j).hi) ∧
      (∀ j, Disjoint (Ioo (curves j).lo (curves j).hi) (H : Set ℝ)) ∧
      (∀ j, ∀ t ∈ Icc (curves j).lo (curves j).hi, (curves j).path t 0 = t) ∧
      (∀ j, (curves j).image ⊆ V) ∧
      (∀ s, s ∉ H → ∀ x ∈ firstFiber V s, ∃ j, s ∈ Icc (curves j).lo (curves j).hi ∧
        (curves j).path s ∈ connectedComponentIn (firstFiber V s) x) ∧
      (∀ a b c, c ∈ Icc a b → (H : Set ℝ) ∩ Icc a b ⊆ {c} →
        ∀ x ∈ firstBand V a b,
          (connectedComponentIn (firstBand V a b) x ∩ {y | y 0 = c}).Nonempty ∧
          ∀ z ∈ connectedComponentIn (firstBand V a b) x ∩ {y | y 0 = c},
            connectedComponentIn (firstBand V a b) x ∩ {y | y 0 = c} =
              connectedComponentIn (firstFiber V c) z)

end RealAlgebraicSets.RoadmapProof
