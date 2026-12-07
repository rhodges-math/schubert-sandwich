import SchubertSandwich.Paper.RawCoefficientData
import SchubertSandwich.Paper.RawTargetData
import SchubertSandwich.Paper.IntegerCubeTests

/-!
# The two Boolean verifier predicates

Both predicates use the same wire, source fields, slot and computed coefficient outputs.
Malformed and degree-incompatible inputs are rejected. Rank one has its single canonical
all-false witness; larger ranks use the cleared integer cube tests.
-/

noncomputable section

namespace Sandwich

/-- The upper verifier accepts exactly the guarded common witness prescribed by the paper. -/
def rawUpperAccept (z : List Bool) : Prop :=
  ValidVerifier z ∧ BalancedCode (verifierData z) ∧
    ((inputRank (verifierData z) = 1 ∧ CanonicalWitness z) ∨
      (2 ≤ inputRank (verifierData z) ∧
        slotOfWitnessBits (inputRank (verifierData z)) (inputAccuracy (verifierData z))
          (verifierWitness z) < coefficientCap (inputRank (verifierData z)) ∧
        integerUpperAccept (inputRank (verifierData z)) (inputAccuracy (verifierData z))
          (rawCoefficientMatrix z) (rawCoefficientValue z) (rawCoefficientMarker z)
          (rawTargetNumerator z)
          (slotOfWitnessBits (inputRank (verifierData z)) (inputAccuracy (verifierData z))
            (verifierWitness z))))

/-- The lower verifier adds the strict cube tests on the identical guarded common witness. -/
def rawLowerAccept (z : List Bool) : Prop :=
  ValidVerifier z ∧ BalancedCode (verifierData z) ∧
    ((inputRank (verifierData z) = 1 ∧ CanonicalWitness z) ∨
      (2 ≤ inputRank (verifierData z) ∧
        slotOfWitnessBits (inputRank (verifierData z)) (inputAccuracy (verifierData z))
          (verifierWitness z) < coefficientCap (inputRank (verifierData z)) ∧
        integerLowerAccept (inputRank (verifierData z)) (inputAccuracy (verifierData z))
          (rawCoefficientMatrix z) (rawCoefficientValue z) (rawCoefficientMarker z)
          (rawTargetNumerator z)
          (slotOfWitnessBits (inputRank (verifierData z)) (inputAccuracy (verifierData z))
            (verifierWitness z))))

/-- The upper Boolean output. -/
def rawUpper (z : List Bool) : Bool := by
  classical
  exact decide (rawUpperAccept z)

/-- The lower Boolean output. -/
def rawLower (z : List Bool) : Bool := by
  classical
  exact decide (rawLowerAccept z)

/-- The upper Boolean output has exactly the declared raw acceptance semantics. -/
@[simp] theorem rawUpper_eq_true (z : List Bool) : rawUpper z = true ↔ rawUpperAccept z := by
  classical
  exact decide_eq_true_iff

/-- The lower Boolean output has exactly the declared raw acceptance semantics. -/
@[simp] theorem rawLower_eq_true (z : List Bool) : rawLower z = true ↔ rawLowerAccept z := by
  classical
  exact decide_eq_true_iff

/-- Inclusion holds on every wire input, with no mathematical validity premise. -/
theorem rawLowerAccept_implies_upper (z : List Bool) : rawLowerAccept z → rawUpperAccept z := by
  rintro ⟨hv, hb, h | ⟨hn, hs, hi⟩⟩
  · exact ⟨hv, hb, Or.inl h⟩
  · exact ⟨hv, hb, Or.inr ⟨hn, hs, hi.1⟩⟩

end Sandwich
