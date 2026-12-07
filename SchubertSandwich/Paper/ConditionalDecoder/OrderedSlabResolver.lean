import SchubertSandwich.Paper.ConditionalDecoder.SlabSyntaxLiterals
import SchubertSandwich.Paper.ConditionalDecoder.SlabLiteralCalls
import SchubertSandwich.Paper.ConditionalDecoder.QELiteralAddressWords

/-! # Dispatch packed literal addresses to the earlier-record protocol -/

namespace Sandwich

open Complexity PolynomialSystems RelativizedClasses

/-- Resolve one literal from its short tag and the addresses appropriate to that tag. -/
def resolveSlabLiteralWord (coefficient relation booleanNode : List Bool → List Bool)
    (word : List Bool) :
    List Bool :=
  if word[0]?.getD false then
    let payload := word.drop 3
    if word[1]?.getD false then coefficient payload
    else if word[2]?.getD false then booleanNode payload
    else relation payload
  else [false, false]

/-- The resolver uses bounded reads of tags and one call into the corresponding field reader. -/
theorem resolveSlabLiteralWord_mem_FP {C R S A : List Bool → List Bool}
    (hc : C ∈ FP) (hr : R ∈ FP) (hs : S ∈ FP) (ha : A ∈ FP) :
    (fun x => resolveSlabLiteralWord (fun y => C (pair x y)) (fun y => R (pair x y))
      (fun y => S (pair x y)) (A x)) ∈ FP := by
  have body := mem_FP_pair id_mem_FP (drop_mem_FP ha (UnaryFn.const 3))
  exact FPPred.ite_mem_FP (FPPred.getBit ha (UnaryFn.const 0))
    (FPPred.ite_mem_FP (FPPred.getBit ha (UnaryFn.const 1)) (mem_FP_comp body hc)
      (FPPred.ite_mem_FP (FPPred.getBit ha (UnaryFn.const 2)) (mem_FP_comp body hs)
        (mem_FP_comp body hr))) (constFn_mem_FP [false, false])

/-- A coefficient reader may suspend. The other two fields return an immediate bit. -/
theorem resolveSlabLiteralWord_spec (C R S : List Bool → List Bool)
    (address : Option RealQELiteralAddress) :
    resolveSlabLiteralWord C R S (qeLiteralAddressCode address) =
      match address with
      | none => [false, false]
      | some (.relation i bit) => R (pair i.bits bit.bits)
      | some (.coefficient i slot bit) => C (pair i.bits (pair slot.bits bit.bits))
      | some (.booleanNode i bit) => S (pair i.bits bit.bits) := by
  cases address with
  | none => rfl
  | some a => cases a <;> rfl

end Sandwich
