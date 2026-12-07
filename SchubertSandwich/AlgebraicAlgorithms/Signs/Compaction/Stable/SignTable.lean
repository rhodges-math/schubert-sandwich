import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.CompressedSignTable
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Stable.Output
import Mathlib.Data.List.Nodup

/-! # A sign table built in the circuit's stable compaction order -/

namespace PolynomialSystems

open Matrix

/-- Enumerate the passing indices in their original order. -/
def stableIndices {m : ℕ} (keep : Fin m → Bool) : List (Fin m) :=
  (List.ofFn id).filter keep

/-- An index appears in the stable enumeration exactly when its flag is true. -/
theorem stableIndices_mem {m : ℕ} (keep : Fin m → Bool) (i : Fin m) :
    i ∈ stableIndices keep ↔ keep i = true := by
  simp only [stableIndices, List.mem_filter, List.mem_ofFn, id_eq]
  exact and_iff_right ⟨i, rfl⟩

/-- The stable enumeration contains each retained index once. -/
theorem stableIndices_nodup {m : ℕ} (keep : Fin m → Bool) : (stableIndices keep).Nodup :=
  ((List.nodup_ofFn).mpr Function.injective_id).filter keep

/-- Use the very same index at each slot as the circuit's stable filter. -/
noncomputable def stableIndicesEquiv {m : ℕ} (keep : Fin m → Bool) :
    Fin (stableIndices keep).length ≃ {i // keep i = true} := by
  let f (slot : Fin (stableIndices keep).length) : {i // keep i = true} :=
    ⟨(stableIndices keep)[slot.val], (stableIndices_mem keep _).mp (List.getElem_mem _)⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j he
    apply Fin.ext
    exact (List.Nodup.getElem_inj_iff (i := i.val) (j := j.val)
      (stableIndices_nodup keep)).mp (congrArg Subtype.val he)
  · intro j
    obtain ⟨n, hn, he⟩ := List.getElem_of_mem ((stableIndices_mem keep j.val).mpr j.property)
    exact ⟨⟨n, hn⟩, Subtype.ext he⟩

/-- The equivalence returns the index at the corresponding position in the stable list. -/
theorem stableIndicesEquiv_val {m : ℕ} (keep : Fin m → Bool)
    (slot : Fin (stableIndices keep).length) (default : Fin m) :
    (stableIndicesEquiv keep slot).val = (stableIndices keep).getD slot.val default :=
  (List.getD_eq_getElem _ _ slot.isLt).symm

/-- Restricting an injective matrix-vector map to the flagged columns preserves injectivity. -/
theorem restrictQueryIndices_mulVec_injective {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℚ)
    (hA : Function.Injective A.mulVec) (keep : Fin m → Bool)
    (c : Fin n ≃ {i // keep i = true}) :
    Function.Injective (A.submatrix id (Subtype.val ∘ c)).mulVec := by
  let B := A.submatrix id (Subtype.val : {i // keep i = true} → Fin m)
  have hB : Function.Injective B.mulVec :=
    restrictQueryColumns_mulVec_injective (keep := fun i => keep i = true) A hA
  intro v w hvw
  have hvwB : B.mulVec (v ∘ c.symm) = B.mulVec (w ∘ c.symm) := by
    funext i
    change (∑ j, A i j.val * v (c.symm j)) = ∑ j, A i j.val * w (c.symm j)
    rw [← c.sum_comp (fun j => A i j.val * v (c.symm j)),
      ← c.sum_comp (fun j => A i j.val * w (c.symm j))]
    simpa only [c.symm_apply_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      Function.comp_apply, id_eq] using congrFun hvw i
  funext i
  simpa only [Function.comp_apply, c.symm_apply_apply] using congrFun (hB hvwB) (c i)

end PolynomialSystems
