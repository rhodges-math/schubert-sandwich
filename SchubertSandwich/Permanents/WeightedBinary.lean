import SchubertSandwich.Permanents.WeightedBinaryStep
import Complexitylib.Mathlib.NatBits

/-! # Binary replacement of one weighted edge

Each digit adds a prefix vertex and two branch vertices. Expanding the remaining digits
at the new prefix gives exactly the represented weight after private-vertex contraction.
-/

namespace Permanents

/-- The vertex set after adding three private vertices for each binary digit. -/
def BinaryExpansionIndex (ι : Type*) : ℕ → Type _
  | 0 => ι
  | depth + 1 => BinaryExpansionIndex (Option (Option (Option ι))) depth

/-- A finite original vertex set gives a finite binary expansion. -/
instance binaryExpansionFintype {ι : Type*} [Fintype ι] (depth : ℕ) :
    Fintype (BinaryExpansionIndex ι depth) := by
  induction depth generalizing ι with
  | zero => exact inferInstanceAs (Fintype ι)
  | succ depth ih => exact ih

/-- Equality remains decidable after adjoining the private vertices. -/
instance binaryExpansionDecidableEq {ι : Type*} [DecidableEq ι] (depth : ℕ) :
    DecidableEq (BinaryExpansionIndex ι depth) := by
  induction depth generalizing ι with
  | zero => exact inferInstanceAs (DecidableEq ι)
  | succ depth ih => exact ih

/-- The number of private vertices is three times the bit width. -/
theorem card_binaryExpansion {ι : Type*} [Fintype ι] (depth : ℕ) :
    Fintype.card (BinaryExpansionIndex ι depth) = Fintype.card ι + 3 * depth := by
  induction depth generalizing ι with
  | zero =>
    simpa only [Nat.mul_zero, Nat.add_zero] using
      (Fintype.card_congr (Equiv.refl ι) :
        Fintype.card (BinaryExpansionIndex ι 0) = Fintype.card ι)
  | succ depth ih =>
    change Fintype.card (BinaryExpansionIndex (Option (Option (Option ι))) depth) = _
    rw [ih, Fintype.card_option, Fintype.card_option, Fintype.card_option]
    omega

/-- Updating the remaining edge changes exactly the prefix's incoming weight. -/
theorem binaryEdgeStep_update_remaining {ι R : Type*} [DecidableEq ι] [Zero R] [One R]
    (A : Matrix ι ι R) (target source : ι) (digit remaining : R) :
    (binaryEdgeStep A target source digit 0).updateRow (some (some none))
      (Function.update ((binaryEdgeStep A target source digit 0) (some (some none)))
        (some (some (some source))) remaining) =
      binaryEdgeStep A target source digit remaining := by
  funext row col
  rcases row with _ | (_ | (_ | row)) <;>
    rcases col with _ | (_ | (_ | col)) <;>
    simp [binaryEdgeStep, oneOutMatrix, Matrix.updateRow_apply, Function.update_apply]

/-- Replace one matrix entry by the binary branching graph for the indicated digits. -/
def binaryEdgeExpansion {ι : Type*} [DecidableEq ι] (bits : List Bool)
    (A : Matrix ι ι ℕ) (target source : ι) :
    Matrix (BinaryExpansionIndex ι bits.length) (BinaryExpansionIndex ι bits.length) ℕ :=
  match bits with
  | [] => A.updateRow target (Function.update (A target) source 0)
  | bit :: bits => binaryEdgeExpansion bits
      (binaryEdgeStep A target source (if bit then 1 else 0) 0)
      (some (some none)) (some (some (some source)))

/-- The binary branching graph has the same permanent as the represented weighted edge. -/
theorem permanent_binaryEdgeExpansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bits : List Bool) (A : Matrix ι ι ℕ) (target source : ι) :
    permanent (binaryEdgeExpansion bits A target source) =
      permanent (A.updateRow target (Function.update (A target) source (Nat.fromBitsLE bits))) := by
  induction bits generalizing ι with
  | nil => rfl
  | cons bit bits ih =>
    change permanent (binaryEdgeExpansion bits
      (binaryEdgeStep A target source (if bit then 1 else 0) 0)
      (some (some none)) (some (some (some source)))) = _
    rw [ih, binaryEdgeStep_update_remaining, permanent_binaryEdgeStep]
    cases bit <;> simp [Nat.fromBitsLE_cons, Nat.mul_comm]

end Permanents
