import SchubertSandwich.Paper.SignedCoefficientTracePayload
import SchubertSandwich.Paper.SignedCoefficientTracePhase
import SchubertSandwich.Paper.SignedCoefficientTraceProduct

/-! # Checkpoint junctions as equality of signed monomials -/

noncomputable section

namespace Sandwich

/-- The decoded signed monomial at a selected checkpoint. -/
def dividedPayloadState (word : Fin 3) (z bits : List Bool) (j : ℕ) :
    DividedPathState (inputDimension z) :=
  dividedPhaseState (inputDimension z) (dividedPayload word z bits) j

/-- The raw junction checks agree with the four mathematical endpoint equalities. -/
theorem dividedTraceJunctions_iff (negative : Bool) (z bits : List Bool)
    (hs : ∀ word : Fin 3, DividedPhaseChecked word z (dividedPayload word z bits)) :
    DividedTraceJunctions negative z bits ↔
      dividedPayloadState 0 z bits 0 = dividedStaircase (inputDimension z) ∧
      dividedPayloadState 1 z bits 0 = dividedStaircase (inputDimension z) ∧
      dividedPayloadState 2 z bits 0 = dividedProductState
        (dividedPayloadState 0 z bits (dividedWordLength 0 z))
        (dividedPayloadState 1 z bits (dividedWordLength 1 z)) ∧
      dividedPayloadState 2 z bits (dividedWordLength 2 z) = (negative, 0) := by
  let n := inputDimension z
  let C (word : Fin 3) := dividedPhaseCell n (dividedPayload word z bits)
  let S (word : Fin 3) := dividedPayloadState word z bits
  let L (word : Fin 3) := dividedWordLength word z
  have hsign (word : Fin 3) (j : ℕ) (hj : j ≤ L word) : (S word j).1.toNat = C word j 1 :=
    dividedPhaseState_sign n _ _ ((hs word).2.2.1 j (Nat.lt_succ_of_le hj)).1
  have hsign0 (word : Fin 3) := hsign word 0 (Nat.zero_le _)
  have hsignL (word : Fin 3) := hsign word (L word) le_rfl
  change (C 0 0 1 = 0 ∧ C 1 0 1 = 0 ∧
    C 2 0 1 = ((S 0 (L 0)).1 ^^ (S 1 (L 1)).1).toNat ∧ C 2 (L 2) 1 = negative.toNat ∧
    ∀ i < n, C 0 0 (i + 2) = n - 1 - i ∧ C 1 0 (i + 2) = n - 1 - i ∧
      C 2 0 (i + 2) = C 0 (L 0) (i + 2) + C 1 (L 1) (i + 2) ∧ C 2 (L 2) (i + 2) = 0) ↔ _
  rw [← hsign0 0, ← hsign0 1, ← hsign0 2, ← hsignL 2]
  change ((S 0 0).1.toNat = false.toNat ∧ (S 1 0).1.toNat = false.toNat ∧
    (S 2 0).1.toNat = ((S 0 (L 0)).1 ^^ (S 1 (L 1)).1).toNat ∧
    (S 2 (L 2)).1.toNat = negative.toNat ∧ _) ↔ _
  simp only [dividedSign_value_eq]
  constructor
  · rintro ⟨h₀, h₁, h₂, h₃, hf⟩
    exact ⟨Prod.ext h₀ (funext fun i => (hf i.val i.isLt).1),
      Prod.ext h₁ (funext fun i => (hf i.val i.isLt).2.1),
      Prod.ext h₂ (funext fun i => (hf i.val i.isLt).2.2.1),
      Prod.ext h₃ (funext fun i => (hf i.val i.isLt).2.2.2)⟩
  · rintro ⟨h₀, h₁, h₂, h₃⟩
    let sign (x : DividedPathState n) := x.1
    refine ⟨congrArg sign h₀, congrArg sign h₁, congrArg sign h₂, congrArg sign h₃, ?_⟩
    intro j hj
    let exponent (x : DividedPathState n) := x.2 ⟨j, hj⟩
    exact ⟨congrArg exponent h₀, congrArg exponent h₁, congrArg exponent h₂,
      congrArg exponent h₃⟩

end Sandwich
