import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelDerivative
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.CoefficientBankDirectory

/-! # Address modular derivative coefficients from the output bank loader -/

namespace RelativizedClasses

open PolynomialSystems Complexity

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- One input word address indexes its derivative polynomial, degree, and bit.
The padded part of the sign-conversion circuit's input is zero. -/
def qeDerivativeCoefficientGate (q : ℕ) (s : QEDNFShape) (wire : ℕ) : AddressedGate :=
  let W := (signedMagnitudeSchedule q).width
  let word := wire / W
  let bit := wire % W
  let atom := word / s.coefficientCount
  let degree := word % s.coefficientCount
  if bit < 2 ^ q then
    .copy (atom * (parallelDerivativeSchedule q 0).width + (degree * 2 ^ q + bit))
  else .constant false

/-- The derivative bank supplies all exact modular inputs to the signed-magnitude stage. -/
theorem qeDerivativeCoefficientGate_pack {q : ℕ} {s : QEDNFShape} {read : ℕ → Bool}
    (p : Fin s.atomCount → Polynomial ℤ)
    (hRead : ∀ (a : Fin s.atomCount) (d : Fin s.coefficientCount) (bit : Fin (2 ^ q)),
      read (a.val * (parallelDerivativeSchedule q 0).width + (d.val * 2 ^ q + bit.val)) =
        modularBit (((p a).coeff d.val : ℤ) : Word q) bit) :
    (fun i : Fin (qeCoefficientCore q s).literalCount => (qeDerivativeCoefficientGate q s
      i.val).eval read) =
      (signedMagnitudeSchedule q).packBlocks (qeCoefficientWordBits q s p) := by
  funext i
  obtain ⟨word, bit, hi⟩ := exists_block_address i
  simp only [qeDerivativeCoefficientGate, LayerSchedule.packBlocks, hi,
    block_address_div word bit, block_address_mod word bit]
  by_cases hb : bit.val < 2 ^ q
  · rw [ite_eq_left hb, AddressedGate.eval, dite_eq_left hb]
    obtain ⟨a, d, hword⟩ := exists_block_address word
    have hd : word.val / s.coefficientCount = a.val := by rw [hword, block_address_div a d]
    have hm : word.val % s.coefficientCount = d.val := by rw [hword, block_address_mod a d]
    change read (word.val / s.coefficientCount * (parallelDerivativeSchedule q 0).width +
      (word.val % s.coefficientCount * 2 ^ q + bit.val)) =
      qeCoefficientWordBits q s p word ⟨bit.val, hb⟩
    have h := hRead a d ⟨bit.val, hb⟩
    rw [hd, hm]
    refine h.trans ?_
    unfold qeCoefficientWordBits
    have he : (⟨word.val / s.coefficientCount, by rw [hd]; exact a.isLt⟩ : Fin s.atomCount) = a :=
      Fin.ext hd
    rw [he, hm]
  · rw [ite_eq_right hb, AddressedGate.eval, dite_eq_right hb]

/-- The coefficient loader uses only two mixed-radix address decompositions. -/
theorem qeDerivativeCoefficientGate_directory {q : List Bool → ℕ} (hq : UnaryFn q)
    {shape : List Bool → QEDNFShape} (h : QEDNFShapeDirectory shape) :
    DirectoryRouter (fun x _ wire => qeDerivativeCoefficientGate (q x) (shape x) wire) := by
  let N := DirectoryNat.twoPow hq
  let W := (signedMagnitudeDirectory hq).width
  let F := (parallelDerivativeDirectory hq (DirectoryNat.constant 0)).width
  intro packet _ wire hp _ hw
  let bit := hw.mod (W.comp hp)
  let word := hw.div (W.comp hp)
  let count := h.coefficientCount.comp hp
  let stride := N.comp hp
  let atom := word.div count
  let degree := word.mod count
  exact .branch (bit.lt stride)
    (.copy ((atom.mul (F.comp hp)).add ((degree.mul stride).add bit)))
    (DirectoryGate.constant false)

end RelativizedClasses
