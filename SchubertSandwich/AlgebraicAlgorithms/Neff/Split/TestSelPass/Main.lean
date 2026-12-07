import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelPass.Eval
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelPass.Dir
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelPass.Depth
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelPass.Bits

/-! # Tests selection, pass block: the `PassGadget` contract from abstract line gadgets

`passBlock avoid variation` (defined in `TestSelPassDefs`) evaluates one option `(m / 2 ^ c, band)`:
the exact clearance and ray segment tests run through the `avoid` gadget, the eighteen contour
variations of the six cone triangles through the `variation` gadget, and the remaining stages are
explicit word arithmetic. Its bit budget is

  `passBits lbits d r c w = lbits d w (passEndBits d r c) + passSamples d r c + 4 d + r + c + 16`.
-/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-- The pass test takes a polynomial record followed by the center numerator and band words. -/
theorem passBlock_literalCount (avoid variation : ℕ → ℕ → LayerSchedule) (q d r c : ℕ) :
    (passBlock avoid variation q d r c).literalCount = scaledPolynomialRecordWidth q + 2 * 2 ^ q :=
  rfl

/-- The pass test returns one selection record. -/
theorem passBlock_resultCount (avoid variation : ℕ → ℕ → LayerSchedule) (q d r c : ℕ) :
    (passBlock avoid variation q d r c).resultCount = neffSelectionWidth q :=
  rfl

/-- The pass block built on abstract line gadgets satisfies the `PassGadget` contract. -/
theorem passGadget_of_line {avoid variation : ℕ → ℕ → LayerSchedule} {lbits : ℕ → ℕ → ℕ → ℕ}
    (hL : LineGadgets avoid variation lbits) :
    PassGadget (passBlock avoid variation) (passBits lbits) where
  literal q d r c := passBlock_literalCount avoid variation q d r c
  result q d r c := (passBlock_resultCount avoid variation q d r c).ge
  directory hq hd hr hc :=
    passBlockDir hq hd hr hc (hL.avoid_directory hq hd) (hL.variation_directory hq hd)
  depth hq hd _ _ := passBlockDepth_unary hq (hL.avoid_depth hq hd) (hL.variation_depth hq hd)
  bits_poly := passBits_poly hL.bits_poly
  eval q d r c w b rec P m band hr hc hd hP hval hn hfit hq hm hb j := by
    subst hr hc
    exact PassData.eval_data ⟨q, d, b.radiusBits, b.clearanceBits, rec, m, band⟩ hL hd hP hval hn
      hfit hq hm hb b.matchingBits _ j

end RelativizedClasses
