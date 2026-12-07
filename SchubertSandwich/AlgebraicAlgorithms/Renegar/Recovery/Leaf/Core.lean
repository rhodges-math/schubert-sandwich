import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Stable.TensorReadout
import Mathlib.LinearAlgebra.Vandermonde

/-! # The one-test basis uses the first powers through the number of realized signs -/

namespace PolynomialSystems

open RelativizedClasses Matrix

/-- Index the possible leaf signs as negative, zero and positive. -/
def recoveryLeafSignIndex : SignType → Fin 3
  | .neg => 0
  | .zero => 1
  | .pos => 2

/-- Decoding a leaf sign index recovers the original sign. -/
theorem recoveryLeafSignIndex_spec (s : SignType) : ternarySign (recoveryLeafSignIndex s) = s := by
  cases s <;> rfl

/-- Represent a point's single input sign as a one-coordinate vector. -/
def recoveryLeafSigns {X : Type*} (s : X → SignType) (x : X) : Fin 1 → SignType := fun _ => s x

/-- Represent one of the three possible leaf patterns as a singleton sign vector. -/
def recoveryLeafPattern (i : Fin 3) : Fin 1 → SignType := fun _ => ternarySign i

/-- Represent a ternary power as a one-coordinate query exponent. -/
def recoveryLeafPower (i : Fin 3) : Fin 1 → Fin 3 := fun _ => i

/-- Distinct leaf sign indices give distinct singleton patterns. -/
theorem recoveryLeafPattern_injective : Function.Injective recoveryLeafPattern := by
  intro a b h
  have h' := congrFun h 0
  fin_cases a <;> fin_cases b <;> first | rfl | contradiction

/-- The three singleton powers evaluated at the three leaf patterns give the ternary leaf query
matrix. -/
theorem recoveryLeafMatrix_ternary : ternaryQueryMatrix recoveryLeafPower recoveryLeafPattern
    = leafQuery := by
  ext i j
  simp only [ternaryQueryMatrix, ternaryCharacter, Matrix.of_apply, Fintype.prod_unique,
    recoveryLeafPower, recoveryLeafPattern, leafQuery]

/-- The integer leaf query matrix is invertible after mapping its entries to the rationals. -/
theorem recoveryLeafMatrix_unit :
    IsUnit ((integerTernaryQueryMatrix recoveryLeafPower recoveryLeafPattern).map
      (Int.castRingHom ℚ)) := by
  rw [map_integerTernaryQueryMatrix, recoveryLeafMatrix_ternary]
  exact isUnit_leafQuery

/-- Mark the leaf sign columns attained by at least one sample point. -/
noncomputable def recoveryLeafMask {X : Type*} (s : X → SignType) : Fin 3 → Bool :=
  tensorOccupiedColumns (recoveryLeafSignIndex ∘ s)

/-- There are at most three occupied sign columns for a one-coordinate leaf. -/
theorem recoveryLeafMask_length_le {X : Type*} (s : X → SignType) :
    (stableIndices (recoveryLeafMask s)).length ≤ 3 := by
  have h := Fintype.card_le_of_injective
    (Subtype.val ∘ stableIndicesEquiv (recoveryLeafMask s))
    (Subtype.val_injective.comp ((stableIndicesEquiv (recoveryLeafMask s)).injective))
  simpa only [Fintype.card_fin] using h

/-- Negative, zero and positive keep that physical order. Their queries are the low powers in
order. -/
noncomputable def recoveryLeafTable {X : Type*} (s : X → SignType) :
    CompressedSignTable (recoveryLeafSigns s) := by
  let keep := recoveryLeafMask s
  let c := stableIndicesEquiv keep
  let k := (stableIndices keep).length
  let label := fun x => c.symm ⟨recoveryLeafSignIndex (s x), (tensorOccupiedColumns_iff _
    _).mpr ⟨x, rfl⟩⟩
  let patterns := fun j => recoveryLeafPattern (c j).val
  let queries := fun j : Fin k => recoveryLeafPower (j.castLE (recoveryLeafMask_length_le s))
  refine ⟨k, patterns, queries, label, ?_, ?_, ?_, ?_⟩
  · intro x
    funext j
    change ternarySign (c (c.symm _)).val = s x
    rw [c.apply_symm_apply]
    exact recoveryLeafSignIndex_spec (s x)
  · intro j
    obtain ⟨x, hx⟩ := (tensorOccupiedColumns_iff (recoveryLeafSignIndex ∘ s) (c j).val).mp
      (c j).property
    refine ⟨x, c.injective ?_⟩
    change c (c.symm _) = c j
    rw [c.apply_symm_apply]
    exact Subtype.ext hx
  · exact recoveryLeafPattern_injective.comp (Subtype.val_injective.comp c.injective)
  · let u (j : Fin k) : ℚ := signedInteger (ternarySign (c j).val)
    have hu : Function.Injective u := by
      have h : Function.Injective (fun j : Fin 3 => (signedInteger (ternarySign j) : ℚ)) := by
        intro a b he
        fin_cases a <;> fin_cases b <;> first | rfl | exact ((by decide : ¬ _ = _) he).elim
      exact h.comp (Subtype.val_injective.comp c.injective)
    have hM : ternaryQueryMatrix queries patterns = (vandermonde u).transpose := by
      ext i j
      simp only [ternaryQueryMatrix, ternaryCharacter, Matrix.of_apply, Fintype.prod_unique,
        transpose_apply, vandermonde_apply, recoveryLeafPower, recoveryLeafPattern, Fin.val_castLE,
        patterns, queries, u]
    rw [hM, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, isUnit_iff_ne_zero]
    exact det_vandermonde_ne_zero_iff.mpr hu

/-- The leaf table lists the occupied singleton sign patterns in their original index order. -/
theorem recoveryLeafTable_pattern {X : Type*} (s : X → SignType)
    (i : Fin (stableIndices (recoveryLeafMask s)).length) :
    (recoveryLeafTable s).pattern i = recoveryLeafPattern ((stableIndicesEquiv (recoveryLeafMask
      s)) i).val := rfl

/-- The retained leaf query at each index is the corresponding singleton ternary power. -/
theorem recoveryLeafTable_query {X : Type*} (s : X → SignType)
    (i : Fin (stableIndices (recoveryLeafMask s)).length) :
    (recoveryLeafTable s).query i = recoveryLeafPower (i.castLE (recoveryLeafMask_length_le s))
      := rfl

end PolynomialSystems
