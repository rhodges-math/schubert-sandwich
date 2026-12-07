import SchubertSandwich.Paper.ConditionalDecoder.EndpointCoefficientAddress
import SchubertSandwich.Paper.ConditionalDecoder.EndpointDegreeScan
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.RecordStack

/-! # A degree scan can read padded coefficients past the last nonzero term -/

namespace Sandwich

open PolynomialSystems

/-- The degree search's padded address points to exactly the chosen coefficient magnitude bit. -/
theorem endpointDegreeAddress_spec (output : RealQEOutput) (factor inputWidth : ℕ)
    (c : Fin output.length) (a : Fin (output.get c).length) (hc : c.val < factor)
    (ha : a.val < factor) {degree : ℕ} (hd : degree ≤ factor)
    (i : Fin ((inputWidth + 1) * factor)) :
    let stride := (inputWidth + 1) * factor + 1
    (output.outputWord factor inputWidth)[endpointCoefficientAddress factor inputWidth
      (c.val * factor + a.val) (degree * stride + (i.val + 1))]? =
      some (signedCoefficientBit (((output.get c).get a).polynomial.coeff degree) (i.val + 1)) := by
  dsimp only
  have hp : 0 < factor := Nat.zero_lt_of_lt ha
  let j : Fin (factor + 1) := ⟨degree, Nat.lt_succ_of_le hd⟩
  let bit : Fin ((inputWidth + 1) * factor + 1) := ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  unfold endpointCoefficientAddress
  rw [Nat.mul_comm c.val factor, Nat.mul_add_div hp, Nat.div_eq_of_lt ha, Nat.add_zero,
    Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt ha]
  have he : 1 + 3 + (degree * ((inputWidth + 1) * factor + 1) + (i.val + 1)) =
      1 + 3 + j.val * ((inputWidth + 1) * factor + 1) + bit.val := by
    simp only [j, bit]
    omega
  rw [he]
  exact output.outputWord_coefficient factor inputWidth c a hc ha j bit

end Sandwich
