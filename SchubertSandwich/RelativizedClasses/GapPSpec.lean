import SchubertSandwich.RelativizedClasses.Parity

/-! # The difference-of-counts specification -/

namespace RelativizedClasses

/-- GapP consists precisely of differences of two polynomial witness counts. -/
theorem gapP_spec (f : List Bool → ℤ) :
    f ∈ GapP ↔ ∃ plus minus : List Bool → ℕ, plus ∈ SharpP ∧ minus ∈ SharpP ∧
      ∀ x, f x = (plus x : ℤ) - (minus x : ℤ) :=
  Iff.rfl

end RelativizedClasses
