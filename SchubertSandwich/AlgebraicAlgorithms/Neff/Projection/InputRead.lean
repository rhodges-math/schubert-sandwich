import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.InputGate

/-! # Exact polynomial packet readback before the split tree -/

namespace RelativizedClasses

open Polynomial PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private theorem neffRealSeed_coefficient {q denominator : ℕ} (p : Polynomial ℤ) (hDen : 0 <
    denominator)
    (imag : Bool) (degree bit : Fin (2 ^ q)) :
    scaledPolynomialRecordBits (neffRealSplitSeed p denominator hDen)
      ((⟨gaussianCoefficientAddress q imag degree.val bit.val, gaussianCoefficientAddress_lt
        imag degree bit⟩ :
        Fin (gaussianCoefficientCapacity q)).castLE (Nat.le_add_right _ _)) =
      if imag then false else modularBit (p.coeff degree.val : Word q) bit := by
  let x := neffRealSplitSeed p denominator hDen
  let a : Fin (gaussianCoefficientCapacity q) :=
    ⟨gaussianCoefficientAddress q imag degree.val bit.val, gaussianCoefficientAddress_lt
      imag degree bit⟩
  change polynomialWithDenominatorBits (x.numerator.map (gaussianWordReduction q)) x.denominator
    (a.castLE (Nat.le_add_right _ _)) = _
  rw [polynomialWithDenominatorBits_numerator, gaussianPolynomialBits_component, coeff_map]
  cases imag
  · simp only [PolynomialSystems.QuadraticComponents.component_false, gaussianWordReduction_re,
    neffRealSplitSeed_coeff_real,
      Bool.false_eq_true, ite_false, x]
  · simp only [PolynomialSystems.QuadraticComponents.component_true, gaussianWordReduction_im,
    neffRealSplitSeed_coeff_imag,
      Int.cast_zero, ite_true, modularBit, ZMod.val_zero, Nat.zero_testBit, x]

/-- The strided coefficient source and the common denominator produce exactly
the packet required by the split-stage contract. -/
theorem neffProjectionInputGate_pack {q numBase stride denBase denominator : ℕ}
    (p : Polynomial ℤ) (hDen : 0 < denominator) (read : ℕ → Bool)
    (hNum : ∀ (i bit : Fin (2 ^ q)), read (numBase + (i.val * stride + bit.val)) =
      modularBit (p.coeff i.val : Word q) bit)
    (hDenominator : ∀ bit : Fin (2 ^ q), read (denBase + bit.val) = modularBit (denominator
      : Word q) bit)
    (wire : Fin (scaledPolynomialRecordWidth q)) :
    (neffProjectionInputGate q numBase stride denBase wire.val).eval read =
      scaledPolynomialRecordBits (neffRealSplitSeed p denominator hDen) wire := by
  let G := gaussianCoefficientCapacity q
  by_cases h : wire.val < G
  · let j : Fin G := ⟨wire.val, h⟩
    obtain ⟨plane, slot, hj⟩ := exists_block_address
      (show Fin (2 * (2 ^ q * 2 ^ q)) from j)
    obtain ⟨i, bit, hslot⟩ := exists_block_address slot
    have hs : slot.val = i.val * 2 ^ q + bit.val := hslot
    let imag := decide (plane.val = 1)
    have hplane : plane.val = imag.toNat := by
      fin_cases plane <;> decide
    have hAddress : wire.val = gaussianCoefficientAddress q imag i.val bit.val := by
      change j.val = _
      rw [hj, hplane, hs]
      rfl
    have hw : wire = ((⟨gaussianCoefficientAddress q imag i.val bit.val,
      gaussianCoefficientAddress_lt imag i bit⟩ : Fin G).castLE (Nat.le_add_right _ _)) :=
        Fin.ext hAddress
    rw [hw, neffRealSeed_coefficient p hDen imag]
    cases imag
    · exact (neffProjectionInputGate_real read i bit).trans (hNum i bit)
    · exact neffProjectionInputGate_imag read i bit
  · have hw : wire.val < G + 2 ^ q := wire.isLt
    let bit : Fin (2 ^ q) := ⟨wire.val - G, by omega⟩
    have hAddress : wire.val = G + bit.val := by dsimp only [bit]; omega
    have hw' : wire = ⟨G + bit.val, Nat.add_lt_add_left bit.isLt G⟩ := Fin.ext hAddress
    rw [hw']
    change (neffProjectionInputGate q numBase stride denBase (G + bit.val)).eval read =
      polynomialWithDenominatorBits
        ((neffRealSplitSeed p denominator hDen).numerator.map (gaussianWordReduction q))
          (denominator : Word q)
        ⟨G + bit.val, Nat.add_lt_add_left bit.isLt G⟩
    rw [polynomialDenominatorBits_read, neffProjectionInputGate_denominator]
    exact hDenominator bit

end RelativizedClasses
