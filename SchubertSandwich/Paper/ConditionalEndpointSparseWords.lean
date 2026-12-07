import SchubertSandwich.Paper.ConditionalDecoder.SlabShortCoefficientWords
import SchubertSandwich.Paper.ConditionalDecoder.GateCoefficientBits
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.NatDivision

/-! # Compact coefficient templates for the static endpoint atoms -/

namespace Sandwich

open Complexity RelativizedClasses PolynomialSystems

/-- Write an unshifted coefficient in sign-magnitude form, with no negative zero. -/
def endpointMantissaWord (negative : Bool) (magnitude : ℕ) : List Bool :=
  (negative && decide (magnitude ≠ 0)) :: pair magnitude.bits []

/-- Only the binary magnitude and the sign test are needed for a coefficient word. -/
theorem endpointMantissaWord_mem_FP {M : List Bool → ℕ}
    (hm : DirectoryNat M) {negative : List Bool → Prop} [DecidablePred negative]
    (hn : FPPred negative) :
    (fun x => endpointMantissaWord (decide (negative x)) (M x)) ∈ FP := by
  let nonzero := (hm.eq (.constant 0)).not
  have sign := FPPred.flag_mem_FP (hn.and nonzero)
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP sign
    (mem_FP_pair hm (constFn_mem_FP []))) fun x => ?_
  by_cases h₁ : negative x <;> by_cases h₂ : M x = 0 <;> simp [endpointMantissaWord, h₁, h₂]

/-- The code uses the signed integer with the stated magnitude. -/
theorem endpointMantissaWord_spec (negative : Bool) (magnitude : ℕ) :
    endpointMantissaWord negative magnitude =
      smallShiftWord (if negative then -(magnitude : ℤ) else magnitude) 0 := by
  cases negative
  · simp [endpointMantissaWord, smallShiftWord, ShiftedCoefficient.code]
  · by_cases h : magnitude = 0
    · subst magnitude
      decide
    · have pos : 0 < magnitude := Nat.pos_of_ne_zero h
      simp [endpointMantissaWord, smallShiftWord, ShiftedCoefficient.code, h, pos]

/-- A signed two- or three-term row is read by comparing one address per term. -/
def endpointThreeTermsWord (slot a b c : ℕ) (x y z : ℤ) : List Bool :=
  smallShiftWord ((if slot = a then x else 0) + (if slot = b then y else 0) +
    (if slot = c then z else 0)) 0

/-- The address arithmetic may be binary because only comparisons use its numerical value. -/
theorem endpointThreeTermsWord_mem_FP {S A B C : List Bool → ℕ}
    (hs : DirectoryNat S) (ha : DirectoryNat A) (hb : DirectoryNat B) (hc : DirectoryNat C)
    (x y z : ℤ) :
    (fun u => endpointThreeTermsWord (S u) (A u) (B u) (C u) x y z) ∈ FP := by
  let select := fun a b c : Bool =>
    smallShiftWord ((if a then x else 0) + (if b then y else 0) + (if c then z else 0)) 0
  refine mem_FP_of_eq (threeTests_mem_FP (hs.eq ha) (hs.eq hb) (hs.eq hc) select) fun u => ?_
  simp only [select, endpointThreeTermsWord, decide_eq_true_eq]

/-- The derivative link is the row variable minus a count of matching monomials. -/
def endpointDerivativeLinkWord (slot row count : ℕ) : List Bool :=
  if slot = row then smallShiftWord 1 0 else endpointMantissaWord true count

/-- The row match and the multiplicity need only a compact address and a bounded count. -/
theorem endpointDerivativeLinkWord_mem_FP {S R M : List Bool → ℕ}
    (hs : DirectoryNat S) (hr : DirectoryNat R) (hm : DirectoryNat M) :
    (fun x => endpointDerivativeLinkWord (S x) (R x) (M x)) ∈ FP := by
  have positive : FPPred (fun _ : List Bool => True) := (hs.eq hs).of_iff (fun _ => by simp)
  exact FPPred.ite_mem_FP (hs.eq hr) (constFn_mem_FP (smallShiftWord 1 0))
    (endpointMantissaWord_mem_FP hm positive)

/-- The squared row bound uses the tolerance square and the negative derivative square. -/
def endpointDerivativeBoundWord (slot tolerance row dimension : ℕ) (full : Bool) : List Bool :=
  if slot = row + row then smallShiftWord (-1) 0
  else if full ∧ slot = tolerance + tolerance then endpointMantissaWord false dimension
  else smallShiftWord 0 0

/-- The full-dimensional case reads the dimension without expanding the tolerance. -/
theorem endpointDerivativeBoundWord_mem_FP {S T R D : List Bool → ℕ}
    (hs : DirectoryNat S) (ht : DirectoryNat T) (hr : DirectoryNat R) (hd : DirectoryNat D)
    {full : List Bool → Prop} [DecidablePred full] (hf : FPPred full) :
    (fun x => endpointDerivativeBoundWord (S x) (T x) (R x) (D x) (decide (full x))) ∈ FP := by
  have noSign : FPPred (fun _ : List Bool => False) := (hs.eq hs).not.of_iff (fun _ => by simp)
  have pos := endpointMantissaWord_mem_FP hd noSign
  refine mem_FP_of_eq (FPPred.ite_mem_FP (hs.eq (hr.add hr)) (constFn_mem_FP
    (smallShiftWord (-1) 0))
    (FPPred.ite_mem_FP (hf.and (hs.eq (ht.add ht))) pos (constFn_mem_FP (smallShiftWord 0 0))))
    fun x => ?_
  by_cases h : full x <;> simp [h, endpointDerivativeBoundWord]

end Sandwich
