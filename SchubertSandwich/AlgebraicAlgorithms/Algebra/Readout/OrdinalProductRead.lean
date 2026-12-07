import SchubertSandwich.PolynomialSystems.Elimination.FiniteOrdinal

/-! # Quotient and remainder fields of a product ordinal -/

namespace PolynomialSystems.FiniteOrdinal

variable {α β : Type*}

/-- The second ordinal is stored in the low radix field. -/
theorem prod_index_val (A : FiniteOrdinal α) (B : FiniteOrdinal β) (a : α) (b : β) :
    ((A.prod B).index (a, b)).val = (A.index a).val * B.size + (B.index b).val := by
  change (B.index b).val + B.size * (A.index a).val = _
  rw [Nat.mul_comm, Nat.add_comm]

/-- Dividing by the second cardinality reads the first field. -/
theorem prod_index_div (A : FiniteOrdinal α) (B : FiniteOrdinal β) (i : Fin (A.prod B).size) :
    (A.index ((A.prod B).index.symm i).1).val = i.val / B.size := by
  let x := (A.prod B).index.symm i
  have hi : ((A.prod B).index (x.1, x.2)).val = i.val :=
    congrArg Fin.val ((A.prod B).index.apply_symm_apply i)
  have hB := Nat.zero_lt_of_lt (B.index x.2).isLt
  rw [← hi, prod_index_val, Nat.mul_comm (A.index x.1).val, Nat.mul_add_div hB,
    Nat.div_eq_of_lt (B.index x.2).isLt, Nat.add_zero]

/-- The remainder is the second field's ordinal. -/
theorem prod_index_mod (A : FiniteOrdinal α) (B : FiniteOrdinal β) (i : Fin (A.prod B).size) :
    (B.index ((A.prod B).index.symm i).2).val = i.val % B.size := by
  let x := (A.prod B).index.symm i
  have hi : ((A.prod B).index (x.1, x.2)).val = i.val :=
    congrArg Fin.val ((A.prod B).index.apply_symm_apply i)
  rw [← hi, prod_index_val, Nat.mul_comm (A.index x.1).val, Nat.mul_add_mod,
    Nat.mod_eq_of_lt (B.index x.2).isLt]

/-- Quotient and remainder also split the encoding of an explicit pair. -/
@[simp] theorem prod_index_div_apply (A : FiniteOrdinal α) (B : FiniteOrdinal β) (a : α) (b : β) :
    ((A.prod B).index (a, b)).val / B.size = (A.index a).val := by
  simpa only [Equiv.symm_apply_apply] using
    (prod_index_div A B ((A.prod B).index (a, b))).symm

/-- Reducing a product ordinal index modulo the second size recovers its second index. -/
@[simp] theorem prod_index_mod_apply (A : FiniteOrdinal α) (B : FiniteOrdinal β) (a : α) (b : β) :
    ((A.prod B).index (a, b)).val % B.size = (B.index b).val := by
  simpa only [Equiv.symm_apply_apply] using
    (prod_index_mod A B ((A.prod B).index (a, b))).symm

/-- A transported ordinal indexes an element through the transporting equivalence. -/
@[simp] private theorem comap_index_val (e : α ≃ β) (B : FiniteOrdinal β) (a : α) :
    ((comap e B).index a).val = (B.index (e a)).val := rfl

/-- The canonical ordinal on `Fin n` uses its original index. -/
@[simp] private theorem fin_index_val {n : ℕ} (i : Fin n) :
    ((fin n).index i).val = i.val := rfl

/-- The left component of a sum ordinal retains its index. -/
@[simp] private theorem sum_index_inl_val (A : FiniteOrdinal α) (B : FiniteOrdinal β) (a : α) :
    ((A.sum B).index (.inl a)).val = (A.index a).val := rfl

/-- The right component of a sum ordinal starts after the entire left ordinal. -/
@[simp] private theorem sum_index_inr_val (A : FiniteOrdinal α) (B : FiniteOrdinal β) (b : β) :
    ((A.sum B).index (.inr b)).val = A.size + (B.index b).val := rfl

end PolynomialSystems.FiniteOrdinal
