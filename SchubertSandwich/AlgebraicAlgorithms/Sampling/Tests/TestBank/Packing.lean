import SchubertSandwich.AlgebraicAlgorithms.Algebra.Polynomials.ChartCoefficientInputs
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks

/-! # Read the original coefficient and chart coordinate words for sampling -/

namespace RelativizedClasses

open Complexity
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The input atom route is uniform in its row, spatial monomial, and local bit. -/
def SamplingChartAtomDirectory (atom : List Bool → ℕ → ℕ → ℕ → AddressedGate) : Prop :=
  ∀ {shape : List Bool → List Bool} {row term bit : List Bool → ℕ}, shape ∈ FP →
    DirectoryNat row → DirectoryNat term → DirectoryNat bit →
    DirectoryGate (fun x => atom (shape x) (row x) (term x) (bit x))

/-- A chart coordinate route is uniform in its coordinate and local bit. -/
def SamplingChartCoordDirectory (coord : List Bool → ℕ → ℕ → AddressedGate) : Prop :=
  ∀ {shape : List Bool → List Bool} {i bit : List Bool → ℕ}, shape ∈ FP →
    DirectoryNat i → DirectoryNat bit → DirectoryGate (fun x => coord (shape x) (i x) (bit x))

/-- The original coefficient pair is followed by the shared chart coordinates. -/
def samplingChartInputRoute (q : ℕ) (atom : ℕ → ℕ → ℕ → AddressedGate)
    (coord : ℕ → ℕ → AddressedGate) (wire : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let W := N * N
  let slot := wire / W
  let bit := wire % W
  if slot < W then atom (slot / N) (slot % N) bit else coord (slot - W) bit

/-- The arithmetic for the mixed input frame uses a compact directory. -/
theorem samplingChartInputRoute_directory {q : List Bool → ℕ}
    {atom : List Bool → ℕ → ℕ → ℕ → AddressedGate} {coord : List Bool → ℕ → ℕ → AddressedGate}
    (hq : UnaryFn q) (ha : SamplingChartAtomDirectory atom) (hc : SamplingChartCoordDirectory
      coord) :
    DirectoryRouter (fun x _ wire => samplingChartInputRoute (q x) (atom x) (coord x) wire) := by
  intro shape _ wire hp _ hw
  let N := DirectoryNat.twoPow (hq.comp hp)
  let W := N.mul N
  let slot := hw.div W
  let bit := hw.mod W
  exact .branch (slot.lt W) (ha hp (slot.div N) (slot.mod N) bit) (hc hp (slot.sub W) bit)

/-- The mixed frame reproduces exactly the abstract input of homogeneous substitution. -/
theorem samplingChartInputRoute_pack {q n : ℕ} (read : ℕ → Bool)
    (atom : ℕ → ℕ → ℕ → AddressedGate) (coord : ℕ → ℕ → AddressedGate)
    (coefficients : ℕ → ℕ → (Word q)[X]) (coordinates : ℕ → (Word q)[X])
    (ha : ∀ (row term : Fin (2 ^ q)) (bit : Fin (2 ^ q * 2 ^ q)),
      (atom row.val term.val bit.val).eval read = polynomialPrefixBits (coefficients row.val
        term.val) bit)
    (hc : ∀ (i : Fin (n + 1)) (bit : Fin (2 ^ q * 2 ^ q)),
      (coord i.val bit.val).eval read = polynomialPrefixBits (coordinates i.val) bit) :
    (fun wire : Fin (chartSubstitutionSource q n).literalCount =>
      (samplingChartInputRoute q atom coord wire.val).eval read) =
      chartSubstitutionInputs coefficients coordinates := by
  funext wire
  let W := 2 ^ q * 2 ^ q
  obtain ⟨slot, bit, h⟩ := exists_block_address (show Fin ((W + (n + 1)) * W) from wire)
  have hw : wire.val / (2 ^ q * 2 ^ q) = slot.val := h ▸ block_address_div slot bit
  have hm : wire.val % (2 ^ q * 2 ^ q) = bit.val := h ▸ block_address_mod slot bit
  rw [samplingChartInputRoute, hw, hm]
  have hPacked : (chartSubstitutionSource q n).contents (chartSubstitutionInputs coefficients
    coordinates)
      0 wire.val = chartSubstitutionInputs coefficients coordinates wire := bitSource_contents
        _ wire
  rw [← hPacked, h]
  by_cases hSlot : slot.val < W
  · let index : Fin (2 ^ q * 2 ^ q) := ⟨slot.val, hSlot⟩
    obtain ⟨row, term, hr⟩ := exists_block_address index
    have hr' : slot.val = row.val * 2 ^ q + term.val := hr
    rw [ite_eq_left hSlot, hr', block_address_div row term, block_address_mod row term]
    exact (ha row term bit).trans (chartSubstitutionInputs_coeff coefficients coordinates row
      term bit).symm
  · let c : Fin (n + 1) := ⟨slot.val - W, by have hs := slot.isLt; omega⟩
    have hc' : W + c.val = slot.val := by dsimp only [c]; omega
    have hAddr : (2 ^ q * 2 ^ q + c.val) * (2 ^ q * 2 ^ q) + bit.val = slot.val * W + bit.val := by
      change (W + c.val) * W + bit.val = _
      rw [hc']
    rw [ite_eq_right hSlot]
    refine (hc c bit).trans ?_
    rw [← hAddr]
    exact (chartSubstitutionInputs_coord coefficients coordinates c bit).symm

end RelativizedClasses
