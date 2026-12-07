import SchubertSandwich.Paper.SignedCoefficientTraceVerifier

/-! # Exact framing of the three checkpoint strings -/

namespace Sandwich

/-- Each checkpoint component is recovered at its prescribed offset. -/
theorem dividedPayload_append (z a b c : List Bool)
    (ha : a.length = dividedPayloadBits 0 z)
    (hb : b.length = dividedPayloadBits 1 z)
    (hc : c.length = dividedPayloadBits 2 z) :
    dividedPayload 0 z (a ++ b ++ c) = a ∧
    dividedPayload 1 z (a ++ b ++ c) = b ∧
    dividedPayload 2 z (a ++ b ++ c) = c := by
  constructor
  · change (a ++ b ++ c).take (dividedPayloadBits 0 z) = a
    rw [List.append_assoc, List.take_left' ha]
  constructor
  · change ((a ++ b ++ c).drop (dividedPayloadBits 0 z)).take (dividedPayloadBits 1 z) = b
    rw [List.append_assoc, List.drop_left' ha, List.take_left' hb]
  · change ((a ++ b ++ c).drop (dividedPayloadBits 0 z + dividedPayloadBits 1 z)).take
      (dividedPayloadBits 2 z) = c
    rw [List.drop_left' (show (a ++ b).length = _ by rw [List.length_append, ha, hb]),
      List.take_of_length_le hc.le]

/-- A string of exactly the required size is recovered by adjoining its three components. -/
theorem dividedPayload_concat (z bits : List Bool) (h : bits.length = dividedWitnessLength z) :
    dividedPayload 0 z bits ++ dividedPayload 1 z bits ++ dividedPayload 2 z bits = bits := by
  let a := dividedPayloadBits 0 z
  let b := dividedPayloadBits 1 z
  let c := dividedPayloadBits 2 z
  have hlen : bits.length = a + b + c := h
  change bits.take a ++ (bits.drop a).take b ++ (bits.drop (a + b)).take c = bits
  have htail : (bits.drop (a + b)).length ≤ c := by
    rw [List.length_drop, hlen]
    omega
  rw [List.take_of_length_le htail, List.append_assoc, ← List.drop_drop,
    List.take_append_drop, List.take_append_drop]

end Sandwich
