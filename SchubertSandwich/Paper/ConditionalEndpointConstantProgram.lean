import SchubertSandwich.Paper.ConditionalEndpointLiteralPlan
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.NatDivision
import SchubertSandwich.PolynomialSystems.DecoderEncoding.RadixThreeMonomials

/-! # A packed program for the coefficients of the constant equations -/

namespace Sandwich

open Complexity RelativizedClasses PolynomialSystems

/-- A packet either contains its immediate line bit or the compact earlier table address. -/
def endpointLiteralReplyWord : Bool ⊕ ℕ → List Bool
  | .inl false => [false]
  | .inl true => [false, true]
  | .inr r => true :: r.bits

private def endpointImmediate (result : Bool) : List Bool :=
  endpointLiteralReplyWord (.inl result)

private theorem endpointImmediate_mem_FP {P : List Bool → Prop} [DecidablePred P]
    (h : FPPred P) : (fun x => endpointImmediate (decide (P x))) ∈ FP := by
  refine mem_FP_of_eq (FPPred.ite_mem_FP h (constFn_mem_FP [false, true])
    (constFn_mem_FP [false])) fun x => ?_
  by_cases e : P x <;> simp [e, endpointImmediate, endpointLiteralReplyWord]

/-- A constant numerator is read using the five compact fields and the selected bit position. -/
def endpointConstantNumeratorReply (b d L start coordinate bin field pos : ℕ) : List Bool :=
  let radius := targetRadiusExponent d L
  let half := endpointHalfLengthPosition b d L coordinate start
  if field = 0 then
    targetPrefixReadWord (endpointMidpointAddress (b * radius) (b * coordinate) L start pos)
  else if field = 1 then endpointImmediate (decide (half = pos ∨ half + 1 = pos))
  else if field = 2 then endpointImmediate (decide (bin < radius ∧ b * (radius - (bin + 1)) = pos))
  else if field = 3 then endpointImmediate (decide (b * (radius - bin) = pos))
  else endpointImmediate (decide (pos = 0))

/-- All numerator branches use compact integer operations and equality tests. -/
theorem endpointConstantNumeratorReply_mem_FP
    {B D L S I M F P : List Bool → ℕ} (hb : DirectoryNat B) (hd : DirectoryNat D)
    (hl : DirectoryNat L) (hs : DirectoryNat S) (hi : DirectoryNat I) (hm : DirectoryNat M)
    (hf : DirectoryNat F) (hp : DirectoryNat P) :
    (fun x => endpointConstantNumeratorReply (B x) (D x) (L x) (S x) (I x) (M x) (F x)
      (P x)) ∈ FP := by
  let radius : DirectoryNat (fun x => targetRadiusExponent (D x) (L x)) :=
    ((DirectoryNat.constant 4).mul hd).mul (hl.add (.constant 2))
  let half : DirectoryNat (fun x => endpointHalfLengthPosition (B x) (D x) (L x) (I x) (S x)) :=
    hb.mul (radius.sub (hi.mul hs))
  have midpoint := endpointMidpointAddress_mem_FP (hb.mul radius) (hb.mul hi) hl hs hp
  have halfBits := endpointImmediate_mem_FP ((half.eq hp).or ((half.add (.constant 1)).eq hp))
  have lower := endpointImmediate_mem_FP ((hm.lt radius).and
    ((hb.mul (radius.sub (hm.add (.constant 1)))).eq hp))
  have upper := endpointImmediate_mem_FP ((hb.mul (radius.sub hm)).eq hp)
  have tolerance := endpointImmediate_mem_FP (hp.eq (.constant 0))
  refine mem_FP_of_eq (FPPred.ite_mem_FP (hf.eq (.constant 0)) midpoint
    (FPPred.ite_mem_FP (hf.eq (.constant 1)) halfBits
      (FPPred.ite_mem_FP (hf.eq (.constant 2)) lower
        (FPPred.ite_mem_FP (hf.eq (.constant 3)) upper tolerance)))) fun x => ?_
  simp only [endpointConstantNumeratorReply, Nat.fromBitsLE_bits]

/-- A signed read needs at most one numerator test or a bit of the common denominator. -/
def endpointConstantCoefficientReply (b d L start coordinate bin field wire slot bit : ℕ) :
    List Bool :=
  if slot = 0 then
    if bit = 0 then [false]
    else endpointConstantNumeratorReply b d L start coordinate bin field (bit - 1)
  else if slot = wire then endpointImmediate
    (decide (bit = 0 ∨ b * targetRadiusExponent d L = bit - 1))
  else [false]

/-- Signed reads use the address of the single nonconstant monomial. -/
theorem endpointConstantCoefficientReply_mem_FP {B D L S I M F W A K : List Bool → ℕ}
    (hb : DirectoryNat B) (hd : DirectoryNat D) (hl : DirectoryNat L) (hs : DirectoryNat S)
    (hi : DirectoryNat I) (hm : DirectoryNat M) (hf : DirectoryNat F) (hw : DirectoryNat W)
    (ha : DirectoryNat A) (hk : DirectoryNat K) :
    (fun x => endpointConstantCoefficientReply (B x) (D x) (L x) (S x) (I x) (M x) (F x)
      (W x) (A x) (K x)) ∈ FP := by
  let pos := hk.sub (.constant 1)
  let zero := hk.eq (.constant 0)
  let radius : DirectoryNat (fun x => targetRadiusExponent (D x) (L x)) :=
    ((DirectoryNat.constant 4).mul hd).mul (hl.add (.constant 2))
  exact FPPred.ite_mem_FP (ha.eq (.constant 0))
    (FPPred.ite_mem_FP zero (constFn_mem_FP [false])
      (endpointConstantNumeratorReply_mem_FP hb hd hl hs hi hm hf pos))
    (FPPred.ite_mem_FP (ha.eq hw) (endpointImmediate_mem_FP (zero.or ((hb.mul radius).eq pos)))
      (constFn_mem_FP [false]))

/-- The coordinate number, bin and kind stored in a constant-equation request. -/
def endpointConstantFields {d L : ℕ}
    (m : Fin d → Fin (targetRadiusExponent d L + 1)) :
    EndpointSlabConstant d → ℕ × ℕ × ℕ
  | .midpoint i => (targetCoordinateNumber i, (m i).val, 0)
  | .halfLength i => (targetCoordinateNumber i, (m i).val, 1)
  | .lower i => (targetCoordinateNumber i, (m i).val, 2)
  | .upper i => (targetCoordinateNumber i, (m i).val, 3)
  | .tolerance => (0, 0, 4)

private theorem endpointConstantNumeratorReply_eq {d L : ℕ} (b start pos : ℕ)
    (m : Fin d → Fin (targetRadiusExponent d L + 1)) (c : EndpointSlabConstant d) :
    let fields := endpointConstantFields m c
    endpointConstantNumeratorReply b d L start fields.1 fields.2.1 fields.2.2 pos =
      endpointLiteralReplyWord (c.bitPlan b start m pos) := by
  cases c with
  | midpoint i =>
    unfold endpointConstantFields endpointConstantNumeratorReply EndpointSlabConstant.bitPlan
    dsimp only
    cases endpointMidpointAddress (b * targetRadiusExponent d L) (b * targetCoordinateNumber i)
      L start pos <;> rfl
  | halfLength i =>
    by_cases h : endpointHalfLengthPosition b d L (targetCoordinateNumber i) start = pos <;>
      simp [endpointConstantFields, endpointConstantNumeratorReply, EndpointSlabConstant.bitPlan, h,
        endpointImmediate]
  | lower i =>
    by_cases h : (m i).val < targetRadiusExponent d L <;>
      simp [endpointConstantFields, endpointConstantNumeratorReply, EndpointSlabConstant.bitPlan, h,
        endpointImmediate]
  | upper i => rfl
  | tolerance => rfl

/-- The packed program agrees with the signed plan at every valid dense monomial slot. -/
theorem endpointConstantCoefficientReply_eq {d L v : ℕ} (b start : ℕ)
    (wire : EndpointSlabConstant d → Fin v) (m : Fin d → Fin (targetRadiusExponent d L + 1))
    (c : EndpointSlabConstant d) {slot : ℕ} (fits : slot < 3 ^ v) (bit : ℕ) :
    let fields := endpointConstantFields m c
    endpointConstantCoefficientReply b d L start fields.1 fields.2.1 fields.2.2
      (3 ^ (wire c).val) slot bit =
      endpointLiteralReplyWord
        (endpointConstantSignedPlan wire b start m c (denseMonomial v 3 slot) bit) := by
  have single : ∀ j, (Finsupp.single (wire c) (1 : ℕ)) j < 3 := by
    intro j
    by_cases h : wire c = j <;> simp [h]
  dsimp only
  unfold endpointConstantCoefficientReply endpointConstantSignedPlan
  have zero := qeDenseMonomial_zero_iff _ _ fits
  have wireAddress := (qeDenseMonomial_eq_iff fits _ single).trans
    (by rw [ternaryMonomialIndex_linear])
  by_cases h0 : slot = 0
  · rw [ite_eq_left h0, ite_eq_left (zero.mpr h0)]
    cases bit with
    | zero => rfl
    | succ bit =>
      exact endpointConstantNumeratorReply_eq b start bit m c
  · rw [ite_eq_right h0, ite_eq_right (fun h => h0 (zero.mp h))]
    by_cases hw : slot = 3 ^ (wire c).val
    · rw [ite_eq_left hw, ite_eq_left (wireAddress.mpr hw)]
      cases bit <;> rfl
    · rw [ite_eq_right hw, ite_eq_right (fun h => hw (wireAddress.mp h))]
      rfl

/-- The common tolerance constant does not use a coordinate or a bin. -/
theorem endpointConstantReply_tolerance (b d L start coordinate bin wire slot bit : ℕ) :
    endpointConstantCoefficientReply b d L start coordinate bin 4 wire slot bit =
      endpointConstantCoefficientReply b d L start 0 0 4 wire slot bit := by
  simp only [endpointConstantCoefficientReply, endpointConstantNumeratorReply]
  rfl

end Sandwich
