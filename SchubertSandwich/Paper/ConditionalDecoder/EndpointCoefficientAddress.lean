import SchubertSandwich.PolynomialSystems.DecoderEncoding.QEOutputLayout
import SchubertSandwich.Paper.ConditionalDecoder.EndpointApproximation
import Complexitylib.Classes.P.NatCodes
import SchubertSandwich.RelativizedClasses.IndexedRootLiteralLength

/-! # The Neff coefficient stream addresses the selected elimination polynomial -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- A root-reading literal is exactly the signed bit of one integral coefficient. -/
theorem RootApproximationData.literals_coefficient (data : RootApproximationData)
    (i : Fin (data.degree + 1)) (bit : Fin (data.coefficientBits + 1)) :
    data.literals[i.val * (data.coefficientBits + 1) + bit.val]? =
      some (signedCoefficientBit (data.coefficient i) bit.val) := by
  unfold RootApproximationData.literals
  rw [flatten_ofFn_cell (stride := data.coefficientBits + 1) _ (fun _ => by simp)
    i bit.val bit.isLt]
  rcases bit with ⟨(_ | j), hj⟩
  · rfl
  · rw [List.getElem?_cons_succ, toBitsLE_eq_map_range, List.getElem?_eq_getElem (by
      simp only [List.length_map, List.length_range]; omega), List.getElem_map,
      List.getElem_range, ← Nat.testBit_eq_decide_div_mod_eq]
    rfl

end RelativizedClasses

namespace Sandwich

open PolynomialSystems RelativizedClasses

/-- The same literal position is offset into the padded coefficient block of the chosen atom. -/
def endpointCoefficientAddress (factor inputWidth polynomialIndex literalAddress : ℕ) : ℕ :=
  polynomialIndex / factor * qeOutputClauseStride factor inputWidth +
    (1 + polynomialIndex % factor * qeOutputAtomStride factor inputWidth + (1 + 3 + literalAddress))

/-- Polynomial literals need no dense copied stream. One address into the elimination output
returns each coefficient bit verbatim. -/
theorem endpointCoefficientAddress_spec (output : RealQEOutput) (factor inputWidth precision : ℕ)
    (c : Fin output.length) (a : Fin (output.get c).length) (hc : c.val < factor)
      (ha : a.val < factor)
    (bound : RenegarOutputBounds output factor inputWidth)
    (nonzero : ((output.get c).get a).polynomial ≠ 0)
    (width : ∀ j, integerMagnitudeWidth (((output.get c).get a).polynomial.coeff j) ≤
      (inputWidth + 1) * factor) :
    let atom := (output.get c).get a
    let data := endpointRootData atom.polynomial nonzero ((inputWidth + 1) * factor) precision width
    ∀ addr < data.literals.length,
      (output.outputWord factor inputWidth)[endpointCoefficientAddress factor inputWidth
        (c.val * factor + a.val) addr]? = data.literals[addr]? := by
  dsimp only
  let atom := (output.get c).get a
  let data := endpointRootData atom.polynomial nonzero ((inputWidth + 1) * factor) precision width
  let stride := data.coefficientBits + 1
  have hp : 0 < factor := Nat.zero_lt_of_lt ha
  have hs : 0 < stride := Nat.succ_pos _
  have hdeg : data.degree ≤ factor :=
    (bound.2.2 _ (List.mem_flatten.mpr
      ⟨output.get c, List.get_mem output c, List.get_mem (output.get c) a⟩)).1
  intro addr haddr
  rw [RootApproximationData.literals_length] at haddr
  have hi : addr / stride < data.degree + 1 := (Nat.div_lt_iff_lt_mul hs).mpr haddr
  let i : Fin (data.degree + 1) := ⟨addr / stride, hi⟩
  let b : Fin stride := ⟨addr % stride, Nat.mod_lt _ hs⟩
  have hadd : i.val * stride + b.val = addr := Nat.div_add_mod' _ _
  have hi' : i.val < factor + 1 := i.isLt.trans_le (Nat.succ_le_succ hdeg)
  let j : Fin (factor + 1) := ⟨i.val, hi'⟩
  change (output.outputWord factor inputWidth)[endpointCoefficientAddress factor inputWidth
    (c.val * factor + a.val) addr]? = data.literals[addr]?
  unfold endpointCoefficientAddress
  rw [Nat.mul_comm c.val factor, Nat.mul_add_div hp, Nat.div_eq_of_lt ha, Nat.add_zero,
    Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt ha, ← hadd]
  rw [show 1 + 3 + (i.val * stride + b.val) = 1 + 3 + i.val * stride + b.val by omega]
  change (output.outputWord factor inputWidth)[c.val * qeOutputClauseStride factor inputWidth +
    (1 + a.val * qeOutputAtomStride factor inputWidth +
      (1 + 3 + j.val * ((inputWidth + 1) * factor + 1) + b.val))]? =
    data.literals[i.val * (data.coefficientBits + 1) + b.val]?
  rw [output.outputWord_coefficient factor inputWidth c a hc ha j b, data.literals_coefficient i b]
  rfl

end Sandwich
