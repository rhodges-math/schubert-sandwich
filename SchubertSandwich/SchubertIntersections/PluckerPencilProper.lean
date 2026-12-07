import SchubertSandwich.SchubertIntersections.PluckerPencilLocus
import Mathlib.Topology.Maps.Proper.Basic

/-! # Proper projection of a Plücker pencil on a closed flag locus

The flag coordinate ranges over a compact space. Intersecting the joint closed
pencil equation with a closed flag locus therefore gives a proper projection
to the scalar parameter line.
-/

namespace SchubertIntersections

open FlagVarieties Topology

/-- The total space of the Plücker pencil restricted to the specified flag locus. -/
abbrev pluckerPencilSpace {n : ℕ} (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (A B : Matrix (Fin n) (Fin n) ℂ) (S : Set (CoordinateFlag ℂ n)) :=
  {z : CoordinateFlag ℂ n × ℂ // z.1 ∈ S ∧ z.1 ∈ pluckerPencilSet a b cut A B z.2}

/-- The scalar parameter of a flag on the restricted Plücker pencil. -/
def pluckerPencilProjection {n : ℕ} (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (A B : Matrix (Fin n) (Fin n) ℂ) (S : Set (CoordinateFlag ℂ n)) :
    pluckerPencilSpace a b cut A B S → ℂ := fun z => z.val.2

/-- The restricted pencil space is a closed subset of the flag-space product. -/
theorem isClosed_pluckerPencilSpace {n : ℕ} (a b : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (A B : Matrix (Fin n) (Fin n) ℂ)
    (S : Set (CoordinateFlag ℂ n)) (hS : IsClosed S) :
    IsClosed {z : CoordinateFlag ℂ n × ℂ | z.1 ∈ S ∧ z.1 ∈ pluckerPencilSet a b cut A B z.2} :=
  (hS.preimage continuous_fst).inter (isClosed_pluckerPencilLocus a b cut A B)

/-- The projection of the pencil on any closed flag locus is proper. -/
theorem isProperMap_pluckerPencilProjection {n : ℕ} (a b : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (A B : Matrix (Fin n) (Fin n) ℂ)
    (S : Set (CoordinateFlag ℂ n)) (hS : IsClosed S) :
    IsProperMap (pluckerPencilProjection a b cut A B S) := by
  have hi : IsProperMap (Subtype.val : pluckerPencilSpace a b cut A B S →
      CoordinateFlag ℂ n × ℂ) :=
    (isClosed_pluckerPencilSpace a b cut A B S hS).isClosedEmbedding_subtypeVal.isProperMap
  exact isProperMap_snd_of_compactSpace.comp hi

end SchubertIntersections
