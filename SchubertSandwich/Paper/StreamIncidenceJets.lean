import SchubertSandwich.Paper.StreamIncidence
import SchubertSandwich.CompactIncidence.MatrixSmoothness
import SchubertSandwich.CompactIncidence.IncidenceSmoothness
import SchubertSandwich.CompactIncidence.SchubertData

/-! # Framed incidence entries and their stream jets

The permutation frame selects one reversed input row. This equality of scalar
functions transports values and both derivative arrays without an extra matrix factor.
-/

noncomputable section

namespace Sandwich

open Encodings CompactIncidence RationalRotations
open scoped Matrix.Norms.Frobenius

attribute [local irreducible] inputWords inputWordLength inputWordLabel inputOccurrenceCount
  inputDimension

/-- Each computed stream is globally smooth, as a component of the unframed incidence. -/
theorem contDiff_inputStreamProduct (k : WithTop ℕ∞) (third : Bool) (z : List Bool)
    (h : ValidPermutationTriple z) : ContDiff ℝ k (inputStreamProduct third z h) := by
  cases third
  · have heq : inputStreamProduct false z h =
        fun y => (incidenceMap 1 (inputWords z h) y).1 := by
      funext y
      have he := congrArg Prod.fst (incidenceMap_eq_inputStreamProducts z h 1 y)
      simpa only [one_mul] using he.symm
    rw [heq]
    exact (contDiff_incidenceMap k 1 (inputWords z h)).fst
  · have heq : inputStreamProduct true z h =
        fun y => (incidenceMap 1 (inputWords z h) y).2 := by
      funext y
      have he := congrArg Prod.snd (incidenceMap_eq_inputStreamProducts z h 1 y)
      simpa only [one_mul] using he.symm
    rw [heq]
    exact (contDiff_incidenceMap k 1 (inputWords z h)).snd

/-- The first framed target entry is the corresponding reversed-permutation row of its stream. -/
theorem incidence_first_stream_entry (z : List Bool) (h : ValidPermutationTriple z)
    (σ : Equiv.Perm (Fin (inputDimension z))) (y : Fin (inputWords z h).dimension → ℝ)
    (i j : Fin (inputDimension z)) :
    (incidenceMap (incidenceRho σ) (inputWords z h) y).1 i j =
      inputStreamProduct false z h y (Fin.revPerm (σ i)) j := by
  rw [incidenceMap_eq_inputStreamProducts]
  exact incidenceRho_mul_apply σ _ i j

/-- The second framed target entry uses the same reversed-permutation row in the other stream. -/
theorem incidence_second_stream_entry (z : List Bool) (h : ValidPermutationTriple z)
    (σ : Equiv.Perm (Fin (inputDimension z))) (y : Fin (inputWords z h).dimension → ℝ)
    (i j : Fin (inputDimension z)) :
    (incidenceMap (incidenceRho σ) (inputWords z h) y).2 i j =
      inputStreamProduct true z h y (Fin.revPerm (σ i)) j := by
  rw [incidenceMap_eq_inputStreamProducts]
  exact incidenceRho_mul_apply σ _ i j


end Sandwich
