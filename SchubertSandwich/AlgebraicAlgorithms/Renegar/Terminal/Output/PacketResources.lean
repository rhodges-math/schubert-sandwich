import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.LayerDirectory
import SchubertSandwich.RelativizedClasses.Lengths
import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.ReadoutResetBudget

/-! # Polynomial address and clock bounds from a compact canonical packet -/

namespace RelativizedClasses

open Complexity

private theorem unary_pow_of_packetLength {α : Type*} {f : List Bool → ℕ} (hf : UnaryFn f)
    (packet : α → List Bool) (resource : α → ℕ) (scaleFactor : ℕ)
    (hResource : ∀ data, 2 ≤ resource data)
    (hLength : ∀ data, (packet data).length ≤ scaleFactor * resource data) :
    ∃ power : ℕ, ∀ data, f (packet data) ≤ resource data ^ power := by
  obtain ⟨cost, hCost⟩ := unaryFn_polynomial_bound hf
  obtain ⟨coefficient, exponent, _, hPolynomial⟩ := registerPolynomial_bound cost scaleFactor
  refine ⟨coefficient.size + exponent, fun data => ?_⟩
  have hBase : 2 ≤ resource data := hResource data
  have hCoeff : coefficient ≤ resource data ^ coefficient.size :=
    (Nat.lt_size_self coefficient).le.trans (Nat.pow_le_pow_left hBase _)
  calc
    _ ≤ cost.eval (packet data).length := hCost (packet data)
    _ ≤ coefficient * resource data ^ exponent :=
      hPolynomial (resource data) (by omega) (packet data).length (hLength data)
    _ ≤ resource data ^ (coefficient.size + exponent) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ hCoeff

/-- A binary width directory and unary clock give a fixed power envelope on every canonical
packet. -/
theorem LayerDirectory.resource_of_packetLength {α : Type*} {family : List Bool → LayerSchedule}
    (hDir : LayerDirectory family) (hDepth : UnaryFn (fun word => (family word).depth))
    (packet : α → List Bool) (resource : α → ℕ) (scaleFactor : ℕ)
    (hResource : ∀ data, 2 ≤ resource data)
    (hLength : ∀ data, (packet data).length ≤ scaleFactor * resource data) :
    ∃ power : ℕ, ∀ data, let r := resource data
      (family (packet data)).depth ≤ r ^ power ∧ (family (packet data)).width ≤ 2 ^
        (r ^ power) := by
  obtain ⟨d, hd⟩ := unary_pow_of_packetLength hDepth packet resource scaleFactor hResource hLength
  obtain ⟨w, hw⟩ := unary_pow_of_packetLength hDir.width.size_unary packet resource scaleFactor
    hResource hLength
  refine ⟨max d w, fun data => ?_⟩
  have positive : 0 < resource data := (by decide : 0 < 2).trans_le (hResource data)
  refine ⟨(hd data).trans (Nat.pow_le_pow_right positive (le_max_left _ _)), ?_⟩
  have hWidth := (hw data).trans (Nat.pow_le_pow_right positive (le_max_right d w))
  exact (Nat.lt_size_self (family (packet data)).width).le.trans (Nat.pow_le_pow_right
    (by decide) hWidth)

end RelativizedClasses
