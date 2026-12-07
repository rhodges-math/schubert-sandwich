import SchubertSandwich.Paper.FactorStreamBounds
import SchubertSandwich.Paper.RotationLocations

/-!
# Exact factors selected by the computed stream

Computed metadata constructs typed locations of the sole polar and phase matrix producers.
The uniform mixed-factor evaluator then applies without unfolding the permutation parser.
-/

noncomputable section

namespace Sandwich

open Encodings CompactIncidence RationalRotations DyadicEvaluation
open scoped Matrix.Norms.Frobenius

/-- The internally constructed location of a stream factor. -/
def inputStreamLocation (third : Bool) (z : List Bool) (h : ValidPermutationTriple z)
    (k : Fin (factorStreamLength third z)) :
    RotationLocation (inputDimension z) (inputWords z h).dimension :=
  RotationLocation.ofMetadata (inputDimension z) (inputWords z h).dimension
    (streamIsPhase third z k.val) (streamActive third z k.val) (streamRadial third z k.val)
    (streamAngular third z k.val) (streamActive_lt_phase third z)
    (streamActive_lt_polar third z h k.isLt) (streamAngular_lt_dimension third z h k.isLt)
    (streamRadial_lt_dimension third z h k.isLt) (streamRadial_ne_angular third z k.isLt)

/-- The typed location retains the computed phase flag. -/
theorem inputStreamLocation_isPhase (third : Bool) (z : List Bool)
    (h : ValidPermutationTriple z) (k : Fin (factorStreamLength third z)) :
    (inputStreamLocation third z h k).isPhase = streamIsPhase third z k.val := by
  exact RotationLocation.ofMetadata_isPhase _ _ _ _ _ _ _ _ _ _ _

/-- The typed location retains the computed matrix-block index. -/
theorem inputStreamLocation_active (third : Bool) (z : List Bool)
    (h : ValidPermutationTriple z) (k : Fin (factorStreamLength third z)) :
    (inputStreamLocation third z h k).active = streamActive third z k.val := by
  exact RotationLocation.ofMetadata_active _ _ _ _ _ _ _ _ _ _ _

/-- The typed location retains the computed angular source coordinate. -/
theorem inputStreamLocation_angular (third : Bool) (z : List Bool)
    (h : ValidPermutationTriple z) (k : Fin (factorStreamLength third z)) :
    (inputStreamLocation third z h k).angular = streamAngular third z k.val := by
  exact RotationLocation.ofMetadata_angular _ _ _ _ _ _ _ _ _ _ _

/-- The unused phase radius is zero, as in the computed factor metadata. -/
theorem inputStreamLocation_radial (third : Bool) (z : List Bool)
    (h : ValidPermutationTriple z) (k : Fin (factorStreamLength third z)) :
    (inputStreamLocation third z h k).radial = streamRadial third z k.val := by
  change (RotationLocation.ofMetadata _ _ _ _ _ _ _ _ _ _ _).radial = _
  rw [RotationLocation.ofMetadata_radial]
  split_ifs with hp
  · have ht : inputWordLength (tailWord third) z ≤ k.val ∧
        k.val < inputWordLength (tailWord third) z + inputDimension z := of_decide_eq_true hp
    change 0 = streamRadial third z k.val
    rw [streamRadial, ite_eq_right (not_lt.mpr ht.1), ite_eq_left ht.2]
  · rfl

/-- One exact matrix factor selected by the parsed input's internal stream. -/
def inputStreamFactor (third : Bool) (z : List Bool) (h : ValidPermutationTriple z)
    (k : Fin (factorStreamLength third z)) :
    (Fin (inputWords z h).dimension → ℝ) →
      Matrix (Fin (inputDimension z)) (Fin (inputDimension z)) ℂ :=
  (inputStreamLocation third z h k).matrix (streamIsAdjoint third z k.val)

/-- Every selected exact factor is smooth in all source coordinates. -/
theorem contDiff_inputStreamFactor (third : Bool) (z : List Bool)
    (h : ValidPermutationTriple z) (k : Fin (factorStreamLength third z)) :
    ContDiff ℝ 2 (inputStreamFactor third z h k) :=
  RotationLocation.contDiff_matrix (inputStreamLocation third z h k)
    (streamIsAdjoint third z k.val)

/-- The concrete mixed-factor table approximates the selected exact factor jet. -/
theorem inputStreamFactor_error (third : Bool) (z : List Bool)
    (h : ValidPermutationTriple z) (k : Fin (factorStreamLength third z))
    (x : ℕ → ℚ) (hθ : |(x (streamAngular third z k.val) : ℝ)| ≤ 1) (a : ℕ) :
    MatrixJetClose (matrixJetOfNat (2 * inputDimension z) (inputWords z h).dimension
      (natMatrixJetMap (fun q : ℚ => (q : ℝ))
        (rotationFactorJet (streamIsPhase third z k.val) (streamIsAdjoint third z k.val)
          (inputDimension z) (streamActive third z k.val) (streamRadial third z k.val)
          (streamAngular third z k.val) (x (streamRadial third z k.val))
          (x (streamAngular third z k.val)) a)))
      ((secondJet (fun i : Fin (inputWords z h).dimension =>
          (Pi.single i 1 : Fin (inputWords z h).dimension → ℝ))
        (inputStreamFactor third z h k) (fun i => (x i.val : ℝ))).map complexRealFinMatrix)
      ((1 / 2 : ℝ) ^ a) := by
  have hangle : |(x (inputStreamLocation third z h k).angular : ℝ)| ≤ 1 := by
    rw [inputStreamLocation_angular]
    exact hθ
  have he := RotationLocation.error (inputStreamLocation third z h k)
    (streamIsAdjoint third z k.val) x hangle a
  rw [inputStreamLocation_isPhase, inputStreamLocation_active,
    inputStreamLocation_radial, inputStreamLocation_angular] at he
  exact he

end Sandwich
