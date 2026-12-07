import SchubertSandwich.AlgebraicAlgorithms.Algebra.TaylorNumeratorDirectory

/-! # Gather the weighted power coefficients into a dense Gaussian word -/

namespace RelativizedClasses

open Complexity Polynomial
open scoped Polynomial

/-- A dense Gaussian coefficient bit reads the corresponding retained tensor row. -/
def weightedPowerOutputGate (q wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let H := taylorBankHalf q
  let block := wire / (n * n)
  let j := wire % (n * n) / n
  let i := wire % (n * n) % n
  if j < H then .copy ((block * H + j) * (wordSumSchedule q).width + i) else .constant false

/-- Expose the standard coefficient order to the next arithmetic stage. -/
abbrev weightedPowerSchedule (q degree : ℕ) : LayerSchedule :=
  (taylorNumeratorSchedule q degree).routeInto (bitSource (gaussianCoefficientCapacity q))
    (weightedPowerOutputGate q)

/-- The dense output is the required prefix, with zero words after the retained degree. -/
theorem weightedPowerSchedule_eval {q degree : ℕ} (hq : 2 ≤ q) (hdeg : degree < taylorBankHalf q)
    (p : GaussianModPolynomial q) (d : ZMod (2 ^ (2 ^ q))) (L : GaussianModPolynomial q)
    (hout : (weightedPowerSumMod degree p d L).natDegree < taylorBankHalf q)
    (bit : Fin (gaussianCoefficientCapacity q)) :
    (weightedPowerSchedule q degree).circuit.eval (taylorPowerInputs L (taylorDenominatorBasis
      d) p) bit =
      gaussianPolynomialBits (weightedPowerSumMod degree p d L) bit := by
  obtain ⟨block, slot, h⟩ := exists_block_address (show Fin (2 * (2 ^ q * 2 ^ q)) from bit)
  obtain ⟨j, i, hs⟩ := exists_block_address slot
  let imag := decide (block.val = 1)
  have himag : imag.toNat = block.val := by
    by_cases he : block.val = 1
    · simp [imag, he]
    · have hz : block.val = 0 := by have hb := block.isLt; omega
      simp [imag, hz]
  have haddr : bit.val = gaussianCoefficientAddress q imag j.val i.val := by
    rw [gaussianCoefficientAddress, himag, h, hs]
  have hi : bit = ⟨gaussianCoefficientAddress q imag j.val i.val,
      gaussianCoefficientAddress_lt imag j i⟩ := Fin.ext haddr
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents]
  conv_rhs => rw [hi, gaussianPolynomialBits_component]
  have hBlock : bit.val / (2 ^ q * 2 ^ q) = block.val := by
    change bit.val = block.val * (2 ^ q * 2 ^ q) + slot.val at h
    rw [h]
    exact block_address_div block slot
  have hSlot : bit.val % (2 ^ q * 2 ^ q) = slot.val := by rw [h]; exact block_address_mod block slot
  have hCol : slot.val / (2 ^ q) = j.val := by rw [hs]; exact block_address_div j i
  have hBit : slot.val % (2 ^ q) = i.val := by rw [hs]; exact block_address_mod j i
  simp only [weightedPowerOutputGate, hBlock, hSlot, hCol, hBit]
  by_cases hj : j.val < taylorBankHalf q
  · rw [ite_eq_left hj, AddressedGate.eval, ← himag]
    exact taylorNumeratorSchedule_contents hq hdeg p d L imag ⟨j.val, hj⟩ i
  · rw [ite_eq_right hj, AddressedGate.eval, Polynomial.coeff_eq_zero_of_natDegree_lt
      (hout.trans_le (le_of_not_gt hj)), map_zero]
    simp only [modularBit, ZMod.val_zero, Nat.zero_testBit]

/-- The output gather uses only quotient and remainder in the chosen word widths. -/
theorem weightedPowerDirectory {q degree : List Bool → ℕ}
    (hq : UnaryFn q) (hd : DirectoryNat degree) :
    LayerDirectory (fun x => weightedPowerSchedule (q x) (degree x)) := by
  let n := DirectoryNat.twoPow hq
  let H := DirectoryNat.twoPow (hq.sub (UnaryFn.const 1))
  let count := (DirectoryNat.constant 2).mul (n.mul n)
  apply (taylorNumeratorDirectory hq hd).routeInto (LayerDirectory.source count)
  intro shape layer wire hs _ hw
  let w := n.comp hs
  let half := H.comp hs
  let c := w.mul w
  let slot := (hw.mod c).div w
  let row := ((hw.div c).mul half).add slot
  let S := (wordSumDirectory hq).width.comp hs
  exact .branch (slot.lt half) (.copy ((row.mul S).add ((hw.mod c).mod w)))
    (DirectoryGate.constant false)

end RelativizedClasses
