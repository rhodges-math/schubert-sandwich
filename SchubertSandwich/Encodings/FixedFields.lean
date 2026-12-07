import SchubertSandwich.LinearProgramming.Vectors.Blocks
import Mathlib.Data.Vector.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Fixed-width little-endian input fields

The decoder is total and pads truncated fields with false bits. Exact input-length guards
ensure that valid source and target strings are partitioned into the prescribed fields.
-/

namespace Encodings

open Complexity LinearProgramming
open scoped BigOperators

/-- The unsigned value of one fixed-width little-endian field. -/
def fixedFieldValue (width : ℕ) (bits : List Bool) (i : ℕ) : ℕ :=
  binValLE (blockOf width bits i)

/-- Every total field value is below its fixed binary radix. -/
theorem fixedFieldValue_lt (width : ℕ) (bits : List Bool) (i : ℕ) :
    fixedFieldValue width bits i < 2 ^ width := by
  simpa only [fixedFieldValue, length_blockOf] using binValLE_lt (blockOf width bits i)

/-- One fixed binary field as a bounded finite index. -/
def fixedField (width : ℕ) (bits : List Bool) (i : ℕ) : Fin (2 ^ width) :=
  ⟨fixedFieldValue width bits i, fixedFieldValue_lt width bits i⟩

/-- A vector of fixed binary fields in increasing coordinate order. -/
def fixedFields (width d : ℕ) (bits : List Bool) : Fin d → Fin (2 ^ width) :=
  fun i => fixedField width bits i.val

/-- Forgetting the finite bound gives the unsigned field decoder. -/
theorem fixedFields_val (width d : ℕ) (bits : List Bool) (i : Fin d) :
    (fixedFields width d bits i).val = fixedFieldValue width bits i.val := rfl

/-- The canonical string inverse of the fixed-field decoder: concatenate the
existing unsigned little-endian words in increasing field order. -/
def fixedFieldsBits (width d : ℕ) (values : Fin d → Fin (2 ^ width)) : List Bool :=
  (List.range d).flatMap fun i => Nat.toBitsLE width
    (if hi : i < d then (values ⟨i, hi⟩).val else 0)

/-- The canonical field string has exactly the prescribed number of bits. -/
theorem length_fixedFieldsBits (width d : ℕ) (values : Fin d → Fin (2 ^ width)) :
    (fixedFieldsBits width d values).length = d * width := by
  exact length_flatMap_range_const d width _ (fun _ => Nat.length_toBitsLE _ _)

/-- Reading the total decoder on its canonical string recovers every field. -/
theorem fixedFields_fixedFieldsBits (width d : ℕ) (values : Fin d → Fin (2 ^ width)) :
    fixedFields width d (fixedFieldsBits width d values) = values := by
  funext i
  apply Fin.ext
  change binValLE (blockOf width (fixedFieldsBits width d values) i.val) = (values i).val
  have hblock : blockOf width (fixedFieldsBits width d values) i.val =
      Nat.toBitsLE width (values i).val := by
    unfold fixedFieldsBits
    rw [blockOf_flatMap (fun _ => Nat.length_toBitsLE _ _) d i.val i.isLt]
    rw [dite_eq_left i.isLt]
  rw [hblock, binValLE_toBitsLE, Nat.mod_eq_of_lt (values i).isLt]

/-- Distinct coordinate vectors have distinct canonical fixed-field strings. -/
theorem fixedFieldsBits_injective (width d : ℕ) :
    Function.Injective (fixedFieldsBits width d) := by
  intro x y h
  have hfields := congrArg (fixedFields width d) h
  simpa only [fixedFields_fixedFieldsBits] using hfields

/-- On exactly the prescribed input length, no two bitstrings decode to
the same field vector, including zero widths and zero coordinate counts. -/
theorem fixedFields_injective (width d : ℕ) :
    Function.Injective (fun bits : {bits : List Bool // bits.length = d * width} =>
      fixedFields width d bits.val) := by
  intro x y hfields
  apply Subtype.ext
  apply List.ext_getElem
  · exact x.prop.trans y.prop.symm
  · intro j hjx hjy
    have hwidth : 0 < width := by
      by_contra hnot
      have hzero := Nat.eq_zero_of_not_pos hnot
      have hlength := x.prop
      simp only [hzero, Nat.mul_zero] at hlength
      omega
    have hi : j / width < d := (Nat.div_lt_iff_lt_mul hwidth).mpr (by
      rwa [x.prop] at hjx)
    let i : Fin d := ⟨j / width, hi⟩
    have hvalue : fixedFieldValue width x.val i.val = fixedFieldValue width y.val i.val :=
      congrArg Fin.val (congrFun hfields i)
    have hxword := toBitsLE_binValLE (blockOf width x.val i.val)
    have hyword := toBitsLE_binValLE (blockOf width y.val i.val)
    rw [length_blockOf] at hxword hyword
    have hblock : blockOf width x.val i.val = blockOf width y.val i.val :=
      hxword.symm.trans ((congrArg (Nat.toBitsLE width) hvalue).trans hyword)
    have hmod : j % width < width := Nat.mod_lt _ hwidth
    have hbit := congrArg (fun bits : List Bool => bits[j % width]?.getD false) hblock
    rw [blockOf_getD x.val i.val _ hmod, blockOf_getD y.val i.val _ hmod] at hbit
    have hindex : i.val * width + j % width = j := by
      change j / width * width + j % width = j
      rw [Nat.mul_comm]
      exact Nat.div_add_mod j width
    rw [hindex, List.getElem?_eq_getElem hjx, List.getElem?_eq_getElem hjy] at hbit
    exact hbit

/-- Exact fixed-length bitstrings are in bijection with the decoder's
finite coordinate vectors; the inverse is the canonical unsigned word string. -/
def fixedFieldsEquiv (width d : ℕ) :
    {bits : List Bool // bits.length = d * width} ≃ (Fin d → Fin (2 ^ width)) where
  toFun bits := fixedFields width d bits.val
  invFun values := ⟨fixedFieldsBits width d values, length_fixedFieldsBits width d values⟩
  left_inv bits := by
    apply fixedFields_injective width d
    exact fixedFields_fixedFieldsBits width d (fixedFields width d bits.val)
  right_inv := fixedFields_fixedFieldsBits width d

/-- The fixed-string equivalence uses the existing total decoder verbatim. -/
theorem fixedFieldsEquiv_apply (width d : ℕ)
    (bits : {bits : List Bool // bits.length = d * width}) :
    fixedFieldsEquiv width d bits = fixedFields width d bits.val := rfl

/-- Its inverse is exactly the canonical concatenation of unsigned words. -/
theorem fixedFieldsEquiv_symm_apply (width d : ℕ) (values : Fin d → Fin (2 ^ width)) :
    ((fixedFieldsEquiv width d).symm values).val = fixedFieldsBits width d values := rfl

/-- The canonical inverse recovers every exact-length input bitstring. -/
theorem fixedFieldsBits_fixedFields (width d : ℕ) (bits : List Bool)
    (hlength : bits.length = d * width) :
    fixedFieldsBits width d (fixedFields width d bits) = bits :=
  congrArg Subtype.val ((fixedFieldsEquiv width d).symm_apply_apply ⟨bits, hlength⟩)


/-- Finite Boolean coordinate vectors use the same list materialization and
the same fixed-field decoder as the exact-length string equivalence. -/
def fixedFieldBitEquiv (width d : ℕ) :
    (Fin (d * width) → Bool) ≃ (Fin d → Fin (2 ^ width)) :=
  (Equiv.vectorEquivFin Bool (d * width)).symm.trans (fixedFieldsEquiv width d)

/-- The finite bitvector interface decodes its increasing list of bits verbatim. -/
theorem fixedFieldBitEquiv_apply (width d : ℕ) (bits : Fin (d * width) → Bool) :
    fixedFieldBitEquiv width d bits = fixedFields width d (List.ofFn bits) := by
  change fixedFields width d (List.Vector.ofFn bits).toList = _
  rw [List.Vector.toList_ofFn]

/-- Predicate counts are preserved from finite bitvectors to the finite fields. -/
theorem card_fixedFieldBits_predicate (width d : ℕ)
    (p : (Fin d → Fin (2 ^ width)) → Prop) :
    Nat.card {bits : Fin (d * width) → Bool // p (fixedFields width d (List.ofFn bits))} =
      Nat.card {values : Fin d → Fin (2 ^ width) // p values} :=
  Nat.card_congr ((fixedFieldBitEquiv width d).subtypeEquiv
    (fun _ => by rw [fixedFieldBitEquiv_apply]))

/-- Sums over uniformly sampled finite bitvectors are exactly sums over decoded fields. -/
theorem sum_fixedFieldBits {M : Type*} [AddCommMonoid M] (width d : ℕ)
    (f : (Fin d → Fin (2 ^ width)) → M) :
    (∑ bits : Fin (d * width) → Bool, f (fixedFields width d (List.ofFn bits))) =
      ∑ values : Fin d → Fin (2 ^ width), f values :=
  by simpa only [fixedFieldBitEquiv_apply] using Equiv.sum_comp (fixedFieldBitEquiv width d) f

/-- Appending further fields does not change any field in an exact-length prefix. -/
theorem fixedFields_append (width d : ℕ) (headBits tailBits : List Bool)
    (hlength : headBits.length = d * width) :
    fixedFields width d (headBits ++ tailBits) = fixedFields width d headBits := by
  funext i
  apply Fin.ext
  change binValLE (blockOf width (headBits ++ tailBits) i.val) =
    binValLE (blockOf width headBits i.val)
  rw [blockOf_append_of_le]
  rw [hlength]
  exact Nat.mul_le_mul_right width (Nat.succ_le_of_lt i.isLt)

/-- A single fixed-width bit field represents its unsigned finite value,
using the same decoder and the generic field-vector equivalence. -/
def singleFieldBitEquiv (width : ℕ) : (Fin width → Bool) ≃ Fin (2 ^ width) :=
  (Equiv.arrowCongr (finCongr (Nat.one_mul width)).symm (Equiv.refl Bool)).trans
    ((fixedFieldBitEquiv width 1).trans (Equiv.funUnique (Fin 1) (Fin (2 ^ width))))

/-- The single-field equivalence reads field zero of the little-endian decoder. -/
theorem singleFieldBitEquiv_apply (width : ℕ) (bits : Fin width → Bool) :
    singleFieldBitEquiv width bits = fixedField width (List.ofFn bits) 0 := by
  change (fixedFieldBitEquiv width 1
    (fun i => bits (finCongr (Nat.one_mul width) i))) 0 = _
  rw [fixedFieldBitEquiv_apply]
  change fixedField width
    (List.ofFn (fun i => bits (Fin.cast (Nat.one_mul width) i))) 0 = _
  rw [← List.ofFn_congr (Nat.one_mul width).symm bits]

end Encodings
