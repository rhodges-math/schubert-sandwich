import SchubertSandwich.Permanents.OrientationAllocationFields

/-! # Consecutive labels of the forced singleton jobs

The capacity-one sites are exactly the first half of each vertex block. Their numbering
retains the vertex ordinal and the position in that half, including when the site family is empty.
-/

noncomputable section

namespace Permanents

open scoped Classical

private def firstHalfSiteEquiv (V s : ℕ) :
    {site : Fin (V * (2 * s)) // deadlineBlockCapacity V s site = 1} ≃ Fin V × Fin s where
  toFun site := ((finProdFinEquiv.symm site.val).1,
    ⟨(finProdFinEquiv.symm site.val).2.val, by
      have h := site.property
      unfold deadlineBlockCapacity deadlineLocalCapacity at h
      split_ifs at h with hfirst
      · exact hfirst
      · omega⟩)
  invFun pair := ⟨finProdFinEquiv (pair.1, ⟨pair.2.val, by have := pair.2.isLt; omega⟩), by
    simp only [deadlineBlockCapacity, Equiv.symm_apply_apply, deadlineLocalCapacity,
      pair.2.isLt, ite_true]⟩
  left_inv site := by
    apply Subtype.ext
    apply finProdFinEquiv.symm.injective
    dsimp only
    rw [Equiv.symm_apply_apply]
  right_inv pair := by
    apply Prod.ext
    · dsimp only
      exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply
        (pair.1, (⟨pair.2.val, by have := pair.2.isLt; omega⟩ : Fin (2 * s))))
    · apply Fin.ext
      dsimp only
      exact congrArg (fun point : Fin V × Fin (2 * s) => point.2.val)
        (finProdFinEquiv.symm_apply_apply
          (pair.1, (⟨pair.2.val, by have := pair.2.isLt; omega⟩ : Fin (2 * s))))

/-- Number the capacity-one sites by their vertex and their position within the first half. -/
def deadlineForcedSiteNumbering (V s : ℕ) :
    {site : Fin (V * (2 * s)) // deadlineBlockCapacity V s site = 1} ≃ Fin (V * s) :=
  (firstHalfSiteEquiv V s).trans finProdFinEquiv

/-- The ordinal is the within-half position followed by the earlier vertex blocks. -/
theorem deadlineForcedSiteNumbering_val (V s : ℕ)
    (site : {site : Fin (V * (2 * s)) // deadlineBlockCapacity V s site = 1}) :
    (deadlineForcedSiteNumbering V s site).val =
      site.val.val % (2 * s) + s * (site.val.val / (2 * s)) := rfl

/-- The forced-job decoder returns precisely its capacity-one site's original address. -/
theorem AllocationWireFields.forcedSite_readback {V s : ℕ} (hs : 0 < s)
    (fields : AllocationWireFields) (hsegments : fields.segments = s)
    (site : {site : Fin (V * (2 * s)) // deadlineBlockCapacity V s site = 1}) :
    fields.forcedSite (deadlineForcedSiteNumbering V s site).val = site.val.val := by
  have hposition : site.val.val % (2 * s) < s := by
    have h := site.property
    unfold deadlineBlockCapacity deadlineLocalCapacity at h
    change (if site.val.val % (2 * s) < s then 1 else 2) = 1 at h
    split_ifs at h with hfirst
    · exact hfirst
    · omega
  rw [forcedSite, blockWidth, hsegments, deadlineForcedSiteNumbering_val,
    Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hposition, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hposition]
  simpa only [Nat.mul_comm] using Nat.div_add_mod site.val.val (2 * s)

end Permanents
