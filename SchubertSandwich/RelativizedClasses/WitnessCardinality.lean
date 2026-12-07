import SchubertSandwich.RelativizedClasses.Counting
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Vector.Basic

/-! # Witness counts as cardinalities of accepted bitvectors -/

namespace RelativizedClasses

open Complexity
open scoped Classical

/-- The finite filter and the subtype of accepted witnesses have the same cardinality. -/
theorem witnessCount_eq_natCard (verifier : Language) (length : ℕ) (input : List Bool) :
    witnessCount verifier length input =
      Nat.card {bits : Fin length → Bool // pair input (List.ofFn bits) ∈ verifier} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl


/-- Exact-length checked strings and finite Boolean witnesses carry the same accepted choices. -/
def exactWitnessListsEquiv (length : ℕ) (check : List Bool → Prop)
    (hlen : ∀ bits, check bits → bits.length = length) :
    {bits : Fin length → Bool // check (List.ofFn bits)} ≃ {bits : List Bool // check bits} := by
  let vector := Equiv.vectorEquivFin Bool length
  have materialize (bits : Fin length → Bool) :
      (vector.symm bits).val = List.ofFn bits := List.Vector.toList_ofFn _
  refine
    { toFun := fun b => ⟨List.ofFn b.val, b.property⟩
      invFun := fun w =>
        let v : List.Vector Bool length := ⟨w.val, hlen _ w.property⟩
        ⟨vector v, by
          rw [← materialize, Equiv.symm_apply_apply]
          exact w.property⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro b
    apply Subtype.ext
    change vector ⟨List.ofFn b.val, _⟩ = b.val
    have heq : (⟨List.ofFn b.val, hlen _ b.property⟩ : List.Vector Bool length) =
        vector.symm b.val := Subtype.ext (materialize b.val).symm
    rw [heq, Equiv.apply_symm_apply]
  · intro w
    apply Subtype.ext
    let v : List.Vector Bool length := ⟨w.val, hlen _ w.property⟩
    change List.ofFn (vector v) = v.val
    exact (materialize (vector v)).symm.trans
      (congrArg (fun t : List.Vector Bool length => t.val) (vector.symm_apply_apply v))

end RelativizedClasses
