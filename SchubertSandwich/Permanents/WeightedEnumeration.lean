import SchubertSandwich.Permanents.WeightedBinarySupport
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Enumerating the vertices of a binary edge expansion

The original vertex numbers are preserved. Each successive digit appends its prefix
and two branch vertices, so the expanded vertex count is the old order plus three
times the digit count.
-/

namespace Permanents

/-- Extend a vertex enumeration by placing the new private vertex last. -/
def optionAppendEquiv {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) : Option ι ≃ Fin (n + 1) :=
  (Equiv.optionCongr e).trans finSuccEquivLast.symm

/-- Old vertices keep their natural indices when one private vertex is appended. -/
theorem optionAppendEquiv_some {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) (i : ι) :
    (optionAppendEquiv e (some i)).val = (e i).val := by
  simp only [optionAppendEquiv, Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_some,
    finSuccEquivLast_symm_some, Fin.val_castSucc]

/-- The appended private vertex is numbered by the preceding order. -/
theorem optionAppendEquiv_none {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) :
    (optionAppendEquiv e none).val = n := by
  simp only [optionAppendEquiv, Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_none,
    finSuccEquivLast_symm_none, Fin.val_last]

/-- Append the prefix followed by the two branch vertices. -/
def tripleAppendEquiv {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) :
    Option (Option (Option ι)) ≃ Fin (n + 3) :=
  optionAppendEquiv (optionAppendEquiv (optionAppendEquiv e))

/-- Enumerate a binary expansion with old vertices first and successive triples afterward. -/
def binaryExpansionEquiv {ι : Type*} {n : ℕ} (depth : ℕ) (e : ι ≃ Fin n) :
    BinaryExpansionIndex ι depth ≃ Fin (n + 3 * depth) :=
  match depth with
  | 0 => e.trans (finCongr (by omega))
  | depth + 1 => (binaryExpansionEquiv depth (tripleAppendEquiv e)).trans
      (finCongr (by omega))

end Permanents
