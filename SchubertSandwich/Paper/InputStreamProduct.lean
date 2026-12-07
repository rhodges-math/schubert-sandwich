import SchubertSandwich.Paper.InputStreamFactors
import SchubertSandwich.DyadicEvaluation.Rotations.FactorJetError

/-!
# Certified products of the parsed factor streams

The left-accumulated stream is interpreted as a reverse ordered product. The concrete output
algorithm approximates its value and both coordinate derivative arrays.
-/

noncomputable section

namespace Sandwich

open Encodings CompactIncidence RationalRotations DyadicEvaluation
open scoped Matrix.Norms.Frobenius

/-- The exact left-accumulated product selected by the internally computed factor stream. -/
def inputStreamProduct (third : Bool) (z : List Bool) (h : ValidPermutationTriple z)
    (y : Fin (inputWords z h).dimension → ℝ) :
    Matrix (Fin (inputDimension z)) (Fin (inputDimension z)) ℂ :=
  (List.ofFn (fun k => inputStreamFactor third z h k y)).reverse.prod

/-- The concrete integer dyadic numerator produced for a parsed stream component. -/
def inputStreamNumerator (third : Bool) (z : List Bool) (d q a : ℕ)
    (p : ℕ → ℤ) (t : ℕ → ℕ) : ℤ :=
  if q < natJetStateLength (2 * inputDimension z) d then
    rotationProductNumerator (inputDimension z) d (factorStreamLength third z) q a
      (streamIsPhase third z) (streamIsAdjoint third z) (streamActive third z)
      (streamRadial third z) (streamAngular third z)
      (fun k => p (streamRadial third z k)) (fun k => t (streamRadial third z k))
      (fun k => p (streamAngular third z k)) (fun k => t (streamAngular third z k))
  else 0

/-- Every raw scalar query has an explicit polynomial binary magnitude bound. -/
theorem inputStreamNumerator_abs_le (third : Bool) (z : List Bool) (d q a L : ℕ)
    (p : ℕ → ℤ) (t : ℕ → ℕ)
    (hfits : ∀ k, |p k| ≤ (2 : ℤ) ^ L ∧ t k ≤ 2 ^ L) :
    |inputStreamNumerator third z d q a p t| ≤
      (2 : ℤ) ^ rotationProductWidth a L (inputDimension z) (factorStreamLength third z) := by
  unfold inputStreamNumerator
  split_ifs with hq
  · have hnum := natJetLoopEntry_abs_le (2 * inputDimension z) d
      (rotationProductBitBudget a L (inputDimension z) (factorStreamLength third z))
      (factorStreamLength third z)
      (fun i => rotationFactorNumerator (streamIsPhase third z i) (streamIsAdjoint third z i)
        (inputDimension z) (streamActive third z i) (streamRadial third z i)
        (streamAngular third z i) (p (streamRadial third z i)) (t (streamRadial third z i))
        (p (streamAngular third z i)) (t (streamAngular third z i))
        (productPrecision a (2 * inputDimension z) (factorStreamLength third z)))
      (fun i _ => rotationProductFactor_abs_bound _ _ _ _ _ _ _ _
        (hfits _).1 (hfits _).2 (hfits _).1 (hfits _).2 a) hq
    unfold rotationProductNumerator
    exact (dyadicNumerator_abs_le_two_pow _ hnum (a + 1)).trans
      (pow_le_pow_right₀ (by norm_num) (by
        unfold rotationProductWidth natJetLoopWidth dyadicWidth
        omega))
  · simpa only [abs_zero] using (pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) _)

/-- The concrete dyadic output for an entry of the parsed stream's value or derivative array. -/
def inputStreamWords (third : Bool) (z : List Bool) (d q a L : ℕ)
    (p : ℕ → ℤ) (t : ℕ → ℕ) : List Bool :=
  rotationProductWords (inputDimension z) d (factorStreamLength third z) q a L
    (streamIsPhase third z) (streamIsAdjoint third z) (streamActive third z)
    (streamRadial third z) (streamAngular third z)
    (fun k => p (streamRadial third z k)) (fun k => t (streamRadial third z k))
    (fun k => p (streamAngular third z k)) (fun k => t (streamAngular third z k))

/-- Serialized stream output decodes to its integer numerator and common dyadic power. -/
theorem inputStreamWords_value (third : Bool) (z : List Bool) (d q a L : ℕ)
    (p : ℕ → ℤ) (t : ℕ → ℕ)
    (hfits : ∀ k, |p k| ≤ (2 : ℤ) ^ L ∧ t k ≤ 2 ^ L)
    (hq : q < natJetStateLength (2 * inputDimension z) d) :
    rationalWordValue (rotationProductWidth a L (inputDimension z) (factorStreamLength third z))
      (inputStreamWords third z d q a L p t) =
      (inputStreamNumerator third z d q a p t : ℚ) / (2 : ℚ) ^ (a + 1) := by
  rw [inputStreamNumerator, ite_eq_left hq]
  exact rotationProductWords_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun _ _ => ⟨(hfits _).1, (hfits _).2, (hfits _).1, (hfits _).2⟩) hq

/-- Concrete parsed-stream outputs approximate the value, Jacobian and Hessian entries. -/
theorem inputStreamWords_error (third : Bool) (z : List Bool)
    (h : ValidPermutationTriple z) (a L : ℕ) (p : ℕ → ℤ) (t : ℕ → ℕ)
    (hfits : ∀ q, |p q| ≤ (2 : ℤ) ^ L ∧ t q ≤ 2 ^ L) (hpos : ∀ q, 0 < t q)
    (hθ : ∀ k < factorStreamLength third z,
      |(((p (streamAngular third z k) : ℚ) / t (streamAngular third z k) : ℚ) : ℝ)| ≤ 1)
    (order : Fin 3) (u v : Fin (inputWords z h).dimension)
    (i j : Fin (2 * inputDimension z)) :
    |(rationalWordValue (rotationProductWidth a L (inputDimension z) (factorStreamLength third z))
      (inputStreamWords third z (inputWords z h).dimension
        (finiteJetIndex (2 * inputDimension z) (inputWords z h).dimension order u v i j)
        a L p t) : ℝ) -
      jetComponent (matrixEntryJet
        ((secondJet (fun k : Fin (inputWords z h).dimension =>
            (Pi.single k 1 : Fin (inputWords z h).dimension → ℝ))
          (inputStreamProduct third z h)
          (fun k => (((p k.val : ℚ) / t k.val : ℚ) : ℝ))).map complexRealFinMatrix)
        i j) order u v| < (1 / 2 : ℝ) ^ a := by
  apply rotationProductWords_function_error (n := inputDimension z)
    (d := (inputWords z h).dimension) (factorStreamLength third z) a L
    (streamIsPhase third z) (streamIsAdjoint third z) (streamActive third z)
    (streamRadial third z) (streamAngular third z)
    (fun k => p (streamRadial third z k)) (fun k => t (streamRadial third z k))
    (fun k => p (streamAngular third z k)) (fun k => t (streamAngular third z k))
    (inputStreamFactor third z h) (contDiff_inputStreamFactor third z h)
    (fun k => (((p k.val : ℚ) / t k.val : ℚ) : ℝ))
    (fun k _ => ⟨(hfits _).1, (hfits _).2, (hfits _).1, (hfits _).2⟩)
    (fun k _ => ⟨hpos _, hpos _⟩)
    hθ
    (fun k => inputStreamFactor_error third z h k (fun q => (p q : ℚ) / t q)
      (hθ k.val k.isLt)
      (productPrecision a (2 * inputDimension z) (factorStreamLength third z)))
    order u v i j

/-- The concrete integer numerator approximates the selected exact stream jet component. -/
theorem inputStreamNumerator_error (third : Bool) (z : List Bool)
    (h : ValidPermutationTriple z) (a L : ℕ) (p : ℕ → ℤ) (t : ℕ → ℕ)
    (hfits : ∀ q, |p q| ≤ (2 : ℤ) ^ L ∧ t q ≤ 2 ^ L) (hpos : ∀ q, 0 < t q)
    (hθ : ∀ k < factorStreamLength third z,
      |(((p (streamAngular third z k) : ℚ) / t (streamAngular third z k) : ℚ) : ℝ)| ≤ 1)
    (order : Fin 3) (u v : Fin (inputWords z h).dimension)
    (i j : Fin (2 * inputDimension z)) :
    |(((inputStreamNumerator third z (inputWords z h).dimension
          (finiteJetIndex (2 * inputDimension z) (inputWords z h).dimension order u v i j)
          a p t : ℚ) / (2 : ℚ) ^ (a + 1) : ℚ) : ℝ) -
      jetComponent (matrixEntryJet
        ((secondJet (fun k : Fin (inputWords z h).dimension =>
            (Pi.single k 1 : Fin (inputWords z h).dimension → ℝ))
          (inputStreamProduct third z h)
          (fun k => (((p k.val : ℚ) / t k.val : ℚ) : ℝ))).map complexRealFinMatrix)
        i j) order u v| < (1 / 2 : ℝ) ^ a := by
  have he := inputStreamWords_error third z h a L p t hfits hpos hθ order u v i j
  rw [inputStreamWords_value third z (inputWords z h).dimension _ a L p t hfits
    (finiteJetIndex_lt _ _ order u v i j)] at he
  exact he

end Sandwich
