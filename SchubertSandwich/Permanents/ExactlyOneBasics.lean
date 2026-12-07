import Mathlib.Data.List.Basic

/-! # Exactly-one truth constraints -/

namespace Permanents

/-- The number of true entries of a list of literal values. -/
def truthSum (values : List Bool) : ℕ := (values.map Bool.toNat).sum

/-- Exactly one literal occurrence is true. -/
def ExactlyOne (values : List Bool) : Prop := truthSum values = 1

end Permanents
