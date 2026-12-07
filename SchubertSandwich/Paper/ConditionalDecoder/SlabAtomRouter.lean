import SchubertSandwich.Paper.ConditionalDecoder.SlabAtomAddressWords
import SchubertSandwich.Paper.ConditionalDecoder.ShiftedCoefficientWord

/-! # Dispatch the compact coefficient cases -/

namespace Sandwich

open Complexity PolynomialSystems RelativizedClasses LinearProgramming

/-- Gate, bound and endpoint code readers return a result without consulting the truth table. -/
def staticSlabCoefficientReply (code address : List Bool) : List Bool :=
  [false, readShiftedCoefficient code address]

/-- Only the selected bit of the signed magnitude needs to be written. -/
theorem staticSlabCoefficientReply_mem_FP {C A : List Bool → List Bool} (hc : C ∈ FP)
    (ha : A ∈ FP) :
    (fun x => staticSlabCoefficientReply (C x) (A x)) ∈ FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP [false]) (readShiftedCoefficient_mem_FP hc ha)

/-- The static reply contains the one exact coefficient bit. -/
theorem staticSlabCoefficientReply_spec (v : ShiftedCoefficient) (address : ℕ) :
    staticSlabCoefficientReply v.code address.bits = [false, v.read address] := by
  unfold staticSlabCoefficientReply
  rw [readShiftedCoefficient_spec]

/-- One packed tag determines the matching coefficient resolver. -/
def resolveSlabAtomWord (gate maximum offPivot box derivative bin endpoint : List Bool → List Bool)
    (code : List Bool) : List Bool :=
  let tag := code.take 3
  let payload := code.drop 3
  if tag = [false, false, false] then gate payload
  else if tag = [true, false, false] then maximum payload
  else if tag = [false, true, false] then offPivot payload
  else if tag = [true, true, false] then box payload
  else if tag = [false, false, true] then derivative payload
  else if tag = [true, false, true] then bin payload
  else if tag = [false, true, true] then endpoint payload
  else [false, false]

/-- The fixed dispatch table never expands a coefficient or performs a recursive read itself. -/
theorem resolveSlabAtomWord_mem_FP {G M O B D T E Code : List Bool → List Bool}
    (hg : G ∈ FP) (hm : M ∈ FP) (ho : O ∈ FP) (hb : B ∈ FP) (hd : D ∈ FP)
    (ht : T ∈ FP) (he : E ∈ FP) (hc : Code ∈ FP) :
    (fun x => resolveSlabAtomWord (fun y => G (pair x y)) (fun y => M (pair x y))
      (fun y => O (pair x y)) (fun y => B (pair x y)) (fun y => D (pair x y))
      (fun y => T (pair x y)) (fun y => E (pair x y)) (Code x)) ∈ FP := by
  let tag := take_mem_FP hc (UnaryFn.const 3)
  have payload := mem_FP_pair id_mem_FP (drop_mem_FP hc (UnaryFn.const 3))
  let test (t : List Bool) := FPPred.eqString tag (constFn_mem_FP t)
  exact FPPred.ite_mem_FP (test [false, false, false]) (mem_FP_comp payload hg)
    (FPPred.ite_mem_FP (test [true, false, false]) (mem_FP_comp payload hm)
      (FPPred.ite_mem_FP (test [false, true, false]) (mem_FP_comp payload ho)
        (FPPred.ite_mem_FP (test [true, true, false]) (mem_FP_comp payload hb)
          (FPPred.ite_mem_FP (test [false, false, true]) (mem_FP_comp payload hd)
            (FPPred.ite_mem_FP (test [true, false, true]) (mem_FP_comp payload ht)
              (FPPred.ite_mem_FP (test [false, true, true]) (mem_FP_comp payload he)
                (constFn_mem_FP [false, false])))))))

/-- The dispatch fields agree with each named slab-atom case. -/
theorem resolveSlabAtomWord_spec (G M O B D T E : List Bool → List Bool) (a : SlabAtomAddress) :
    resolveSlabAtomWord G M O B D T E a.code =
      match a with
      | .gate i => G i.bits
      | .maximum i s => M (s :: i.bits)
      | .offPivot i => O i.bits
      | .box i upper => B (upper :: i.bits)
      | .derivative i upper => D (upper :: i.bits)
      | .bin i test => T (pair i.bits test.bits)
      | .endpoint => E [] := by
  cases a <;> rfl

end Sandwich
