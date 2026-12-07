import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.CoefficientPrefixRouting
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Flat.UnivariateChart
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.ProjectedChart.PortHasse

/-! # Pack a strided projection bank into contiguous chart inputs -/

namespace RelativizedClasses

open PolynomialSystems Complexity

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Route a coefficient word within its projected coordinate and clear the padding. -/
def projectedChartFromBankRoute (q count slotStride coeffStride wire : ℕ) : AddressedGate :=
  let cells := projectedChartPrefix q
  let start := wire / cells * slotStride
  let inside := wire % cells
  let coefficient := inside / 2 ^ q
  if coefficient < count then .copy (start + (coefficient * coeffStride + inside % 2 ^ q))
  else .constant false

private theorem projectedChartFromBankRoute_eval (q count slotStride coeffStride wire : ℕ)
    (bank : ℕ → Bool) :
    (projectedChartFromBankRoute q count slotStride coeffStride wire).eval bank =
      (coefficientPrefixRoute q count coeffStride (wire % projectedChartPrefix q)).eval
        (fun i => bank (wire / projectedChartPrefix q * slotStride + i)) := by
  dsimp only [projectedChartFromBankRoute, coefficientPrefixRoute]
  by_cases h : wire % projectedChartPrefix q / 2 ^ q < count
  · simp only [ite_eq_left h, AddressedGate.eval]
  · simp only [ite_eq_right h, AddressedGate.eval]

/-- The two compact block addresses select the coordinate and its strided coefficient. -/
theorem projectedChartFromBankRoute_directory {q count slotStride coeffStride : List Bool → ℕ}
    (hq : UnaryFn q) (hc : DirectoryNat count) (hSlot : DirectoryNat slotStride)
    (hCoeff : DirectoryNat coeffStride) :
    DirectoryRouter (fun x _ wire =>
      projectedChartFromBankRoute (q x) (count x) (slotStride x) (coeffStride x) wire) := by
  intro packet _ wire hp _ hw
  let n := (DirectoryNat.twoPow hq).comp hp
  let cells := n.mul n
  let start := (hw.div cells).mul (hSlot.comp hp)
  let inside := hw.mod cells
  let coefficient := inside.div n
  exact .branch (coefficient.lt (hc.comp hp))
    (.copy (start.add ((coefficient.mul (hCoeff.comp hp)).add (inside.mod n))))
    (DirectoryGate.constant false)

/-- A correct strided coefficient reader supplies exactly the chart circuits' packed literals. -/
theorem projectedChartFromBank_inputs {q b coords base : ℕ} (hb : 1 < base)
    (p : Fin coords → Polynomial (MvPolynomial (Fin b) ℤ))
    (hp : ∀ slot, (flattenUnivariate b (p slot)).totalDegree < base)
    (slotStride coeffStride : ℕ) (bank : ℕ → Bool)
    (hRead : ∀ (slot : Fin coords) (e : Fin (b + 1) →₀ ℕ), (∀ i, e i < base) →
      ∀ bit : Fin (2 ^ q),
        bank (slot.val * slotStride + radixExponent base e * coeffStride + bit.val) =
          modularBit ((flattenUnivariate b (p slot)).coeff e : Word q) bit) :
    (fun wire : Fin (coords * projectedChartPrefix q) =>
      (projectedChartFromBankRoute q (base ^ (b + 1)) slotStride coeffStride wire.val).eval bank) =
    projectedChartPortInputs (fun i =>
      radixWordPolynomial (q := q) base (flattenUnivariate b (p i))) := by
  funext wire
  obtain ⟨slot, inside, he⟩ := exists_block_address wire
  have hDiv : wire.val / projectedChartPrefix q = slot.val :=
    he ▸ block_address_div slot inside
  have hMod : wire.val % projectedChartPrefix q = inside.val :=
    he ▸ block_address_mod slot inside
  rw [projectedChartFromBankRoute_eval, hDiv, hMod]
  have hSlot (e : Fin (b + 1) →₀ ℕ) (he : ∀ i, e i < base) (bit : Fin (2 ^ q)) :
      bank (slot.val * slotStride + (radixExponent base e * coeffStride + bit.val)) =
        modularBit ((flattenUnivariate b (p slot)).coeff e : Word q) bit := by
    simpa only [Nat.add_assoc] using hRead slot e he bit
  rw [coefficientPrefixRoute_eval hb (flattenUnivariate b (p slot)) (hp slot)
    coeffStride _ hSlot inside]
  simp only [projectedChartPortInputs, LayerSchedule.packBlocks, hDiv, hMod,
    dite_eq_left inside.isLt]

end RelativizedClasses
