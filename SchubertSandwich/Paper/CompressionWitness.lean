import SchubertSandwich.Paper.CompressionFields

/-! # The complete source witness in a description

The source-cube prefix and the following fixed-width slot field recover every bit of
a correctly sized witness. No condition on the numerical slot value is needed.
-/

namespace Sandwich

open Encodings

/-- The source prefix and its single slot field recover the complete fixed-width witness. -/
theorem witness_eq_cube_append_slot (n p : ℕ) (witness : List Bool)
    (hlen : witness.length = coordinateDimension n * p + slotBits n) :
    witness.take (coordinateDimension n * p) ++
      fixedFieldsBits (slotBits n) 1
        (fun _ => fixedField (slotBits n) (witness.drop (coordinateDimension n * p)) 0) =
      witness := by
  have htail : (witness.drop (coordinateDimension n * p)).length = 1 * slotBits n := by
    rw [List.length_drop, hlen]
    omega
  have hread := fixedFieldsBits_fixedFields (slotBits n) 1
    (witness.drop (coordinateDimension n * p)) htail
  have hsingle : fixedFields (slotBits n) 1 (witness.drop (coordinateDimension n * p)) =
      fun _ => fixedField (slotBits n) (witness.drop (coordinateDimension n * p)) 0 := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  rw [← hsingle, hread]
  exact List.take_append_drop _ _

end Sandwich
