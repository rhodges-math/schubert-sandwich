import SchubertSandwich.Encodings.FixedFields
import SchubertSandwich.Paper.SamplingGrids
import SchubertSandwich.CubeCovers.BitCounts
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Exact binary sampling of the prescribed finite grids

All views use the sole fixed-width little-endian decoder. Target bits are
equal-width pixel indices. Witness bits begin with the source index fields
and end with the guarded unsigned slot field.
-/

namespace Sandwich

open Encodings
open scoped BigOperators

/-- Decode the source fields at the start of the whole common witness string. -/
def sourceIndexOfBits (n s : ℕ) (bits : List Bool) : SourceIndex n s :=
  fixedFields (sourcePrecision n s) (coordinateDimension n) bits

/-- Decode the target pixel fields of the whole target seed string. -/
def targetIndexOfBits (n s : ℕ) (bits : List Bool) : TargetIndex n s :=
  fixedFields (targetCoordinateBits n s) (coordinateDimension n) bits

/-- Decode the unsigned slot following all source-index bits in the common witness. -/
def slotOfWitnessBits (n s : ℕ) (bits : List Bool) : ℕ :=
  fixedFieldValue (slotBits n) (bits.drop (coordinateDimension n * sourcePrecision n s)) 0

/-- The exact target seed bits are in bijection with the finite target grid. -/
def targetBitsEquiv (n s : ℕ) : (Fin (seedLength n s) → Bool) ≃ TargetIndex n s :=
  fixedFieldBitEquiv (targetCoordinateBits n s) (coordinateDimension n)

/-- Target seed equivalence applies the same total decoder used by the raw views. -/
theorem targetBitsEquiv_apply (n s : ℕ) (bits : Fin (seedLength n s) → Bool) :
    targetBitsEquiv n s bits = targetIndexOfBits n s (List.ofFn bits) :=
  fixedFieldBitEquiv_apply _ _ bits

/-- The ordinary decoder sends the exact-width seed space bijectively onto the target grid. -/
theorem targetIndexOfBits_bijective (n s : ℕ) :
    Function.Bijective (fun bits : Fin (seedLength n s) → Bool =>
      targetIndexOfBits n s (List.ofFn bits)) := by
  have h : (fun bits : Fin (seedLength n s) → Bool =>
      targetIndexOfBits n s (List.ofFn bits)) = ⇑(targetBitsEquiv n s) :=
    funext fun bits => (targetBitsEquiv_apply n s bits).symm
  rw [h]
  exact (targetBitsEquiv n s).bijective

/-- The exact source prefix bits are in bijection with the finite source grid. -/
def sourceBitsEquiv (n s : ℕ) :
    (Fin (coordinateDimension n * sourcePrecision n s) → Bool) ≃ SourceIndex n s :=
  fixedFieldBitEquiv (sourcePrecision n s) (coordinateDimension n)

/-- Source prefix equivalence applies the same total source field decoder. -/
theorem sourceBitsEquiv_apply (n s : ℕ)
    (bits : Fin (coordinateDimension n * sourcePrecision n s) → Bool) :
    sourceBitsEquiv n s bits = sourceIndexOfBits n s (List.ofFn bits) :=
  fixedFieldBitEquiv_apply _ _ bits

/-- Split every full witness bitvector into its source-prefix fields and its
unsigned slot field, before applying the coefficient-cap guard. -/
def witnessBitValuesEquiv (n s : ℕ) :
    (Fin (witnessLength n s) → Bool) ≃ SourceIndex n s × Fin (2 ^ slotBits n) :=
  (Fin.appendEquiv (coordinateDimension n * sourcePrecision n s) (slotBits n)).symm.trans
    ((sourceBitsEquiv n s).prodCongr (singleFieldBitEquiv (slotBits n)))

/-- The mixed-width bitvector equivalence is precisely the whole-string
source view and the dropped-suffix slot decoder. -/
theorem witnessBitValuesEquiv_apply (n s : ℕ) (bits : Fin (witnessLength n s) → Bool) :
    witnessBitValuesEquiv n s bits =
      (sourceIndexOfBits n s (List.ofFn bits),
        fixedField (slotBits n)
          ((List.ofFn bits).drop (coordinateDimension n * sourcePrecision n s)) 0) := by
  let a : Fin (coordinateDimension n * sourcePrecision n s) → Bool :=
    fun i => bits (Fin.castAdd (slotBits n) i)
  let b : Fin (slotBits n) → Bool :=
    fun i => bits (Fin.natAdd (coordinateDimension n * sourcePrecision n s) i)
  have hwhole : Fin.append a b = bits := Fin.append_castAdd_natAdd
  have hsplit : List.ofFn bits = List.ofFn a ++ List.ofFn b := by
    rw [← List.ofFn_fin_append, hwhole]
    rfl
  apply Prod.ext
  · change sourceBitsEquiv n s a = _
    rw [sourceBitsEquiv_apply]
    change fixedFields (sourcePrecision n s) (coordinateDimension n) (List.ofFn a) =
      fixedFields (sourcePrecision n s) (coordinateDimension n) (List.ofFn bits)
    rw [hsplit, fixedFields_append _ _ _ _ (List.length_ofFn (f := a))]
  · change singleFieldBitEquiv (slotBits n) b = _
    rw [singleFieldBitEquiv_apply]
    have hdrop : (List.ofFn bits).drop (coordinateDimension n * sourcePrecision n s) =
        List.ofFn b := by
      rw [hsplit]
      simpa only [List.length_ofFn] using
        (List.drop_left : (List.ofFn a ++ List.ofFn b).drop (List.ofFn a).length = List.ofFn b)
    rw [hdrop]

/-- The finite slot value is exactly the canonical total unsigned slot view. -/
theorem witnessBitValuesEquiv_slot (n s : ℕ) (bits : Fin (witnessLength n s) → Bool) :
    (witnessBitValuesEquiv n s bits).2.val = slotOfWitnessBits n s (List.ofFn bits) := by
  rw [witnessBitValuesEquiv_apply]
  rfl

/-- The coefficient-cap guard removes exactly the unused values of the
unsigned slot field and gives the common witness type. -/
def guardedWitnessValuesEquiv (n s : ℕ) :
    {value : SourceIndex n s × Fin (2 ^ slotBits n) // value.2.val < coefficientCap n} ≃
      CoverWitness n s where
  toFun value := (value.val.1, ⟨value.val.2.val, value.prop⟩)
  invFun witness :=
    ⟨(witness.1, ⟨witness.2.val,
      lt_of_lt_of_le witness.2.isLt (coefficientCap_le_two_pow_slotBits n)⟩), witness.2.isLt⟩
  left_inv _ := Subtype.ext (Prod.ext rfl (Fin.ext rfl))
  right_inv _ := Prod.ext rfl (Fin.ext rfl)

/-- Exactly the full-length witness bitvectors passing the slot guard
are in bijection with the finite common witnesses. -/
def witnessBitsEquiv (n s : ℕ) :
    {bits : Fin (witnessLength n s) → Bool //
      slotOfWitnessBits n s (List.ofFn bits) < coefficientCap n} ≃ CoverWitness n s :=
  ((witnessBitValuesEquiv n s).subtypeEquiv
    (fun _ => by rw [witnessBitValuesEquiv_slot])).trans (guardedWitnessValuesEquiv n s)

/-- The guarded bitvector equivalence reads precisely the canonical source
and slot views, without any extra encoding choices or multiplicity. -/
theorem witnessBitsEquiv_apply (n s : ℕ)
    (bits : {bits : Fin (witnessLength n s) → Bool //
      slotOfWitnessBits n s (List.ofFn bits) < coefficientCap n}) :
    witnessBitsEquiv n s bits =
      (sourceIndexOfBits n s (List.ofFn bits.val),
        ⟨slotOfWitnessBits n s (List.ofFn bits.val), bits.prop⟩) := by
  apply Prod.ext
  · change (witnessBitValuesEquiv n s bits.val).1 = _
    rw [witnessBitValuesEquiv_apply]
  · apply Fin.ext
    change (witnessBitValuesEquiv n s bits.val).2.val = _
    exact witnessBitValuesEquiv_slot n s bits.val

/-- Every common-witness predicate has exactly the same count on guarded bits. -/
theorem card_witnessBits_predicate (n s : ℕ) (p : CoverWitness n s → Prop) :
    Nat.card {bits : {bits : Fin (witnessLength n s) → Bool //
        slotOfWitnessBits n s (List.ofFn bits) < coefficientCap n} //
      p (witnessBitsEquiv n s bits)} =
      Nat.card {witness : CoverWitness n s // p witness} :=
  Nat.card_congr ((witnessBitsEquiv n s).subtypeEquiv (fun _ => Iff.rfl))

/-- Predicate counts on all full witness bits are exactly the common-witness
counts when the slot guard is imposed before constructing the finite slot. -/
theorem card_witnessBits_raw (n s : ℕ) (p : CoverWitness n s → Prop) :
    Nat.card {bits : Fin (witnessLength n s) → Bool //
      ∃ hslot : slotOfWitnessBits n s (List.ofFn bits) < coefficientCap n,
        p (sourceIndexOfBits n s (List.ofFn bits),
          ⟨slotOfWitnessBits n s (List.ofFn bits), hslot⟩)} =
      Nat.card {witness : CoverWitness n s // p witness} := by
  let e := Equiv.subtypeSubtypeEquivSubtypeExists
    (fun bits : Fin (witnessLength n s) → Bool =>
      slotOfWitnessBits n s (List.ofFn bits) < coefficientCap n)
    (fun bits => p (witnessBitsEquiv n s bits))
  have hflatten : Nat.card {bits : {bits : Fin (witnessLength n s) → Bool //
          slotOfWitnessBits n s (List.ofFn bits) < coefficientCap n} //
        p (witnessBitsEquiv n s bits)} =
      Nat.card {bits : Fin (witnessLength n s) → Bool //
        ∃ hslot : slotOfWitnessBits n s (List.ofFn bits) < coefficientCap n,
          p (sourceIndexOfBits n s (List.ofFn bits),
            ⟨slotOfWitnessBits n s (List.ofFn bits), hslot⟩)} :=
    Nat.card_congr (e.trans (Equiv.subtypeEquivRight
      (fun _ => by simp only [witnessBitsEquiv_apply])))
  exact hflatten.symm.trans (card_witnessBits_predicate n s p)

/-- Generic raw acceptance equivalence transports counts to the common witnesses. -/
theorem card_witnessBits_of_iff (n s : ℕ) (q : (Fin (witnessLength n s) → Bool) → Prop)
    (p : CoverWitness n s → Prop)
    (hq : ∀ bits, q bits ↔
      ∃ hslot : slotOfWitnessBits n s (List.ofFn bits) < coefficientCap n,
        p (sourceIndexOfBits n s (List.ofFn bits),
          ⟨slotOfWitnessBits n s (List.ofFn bits), hslot⟩)) :
    Nat.card {bits : Fin (witnessLength n s) → Bool // q bits} =
      Nat.card {witness : CoverWitness n s // p witness} :=
  (Nat.card_congr (Equiv.subtypeEquivRight hq)).trans (card_witnessBits_raw n s p)

/-- A Boolean verifier with the exact guarded raw semantics has the geometric witness count. -/
theorem card_acceptedBits_witness (n s : ℕ) (predicate : List Bool → Bool)
    (p : CoverWitness n s → Prop) [DecidablePred p]
    (hpredicate : ∀ bits : Fin (witnessLength n s) → Bool,
      predicate (List.ofFn bits) = true ↔
        ∃ hslot : slotOfWitnessBits n s (List.ofFn bits) < coefficientCap n,
          p (sourceIndexOfBits n s (List.ofFn bits),
            ⟨slotOfWitnessBits n s (List.ofFn bits), hslot⟩)) :
    (CubeCovers.acceptedBits predicate (witnessLength n s)).card =
      ((Finset.univ : Finset (CoverWitness n s)).filter p).card := by
  classical
  have h := card_witnessBits_of_iff n s
    (fun bits => predicate (List.ofFn bits) = true) p hpredicate
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, CubeCovers.acceptedBits] using h

end Sandwich
