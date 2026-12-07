import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Capacity
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.OutputRead
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Construction.Vector

/-! # Removing constant-positive padding leaves the exact derivative-first chart table -/

namespace PolynomialSystems

open Matrix

variable {X : Type*} {m k : ℕ} {s : X → Fin m → SignType}

/-- Padding contributes a factor of one to each query matrix entry. -/
noncomputable def recoveryTrimTable (h : m ≤ k)
    (T : CompressedSignTable (fun x : X => recoveryLocalSign (k := k) 0 (s x))) :
    CompressedSignTable s := by
  let p (row : Fin T.size) (j : Fin m) := T.pattern row (j.castLE h)
  let e (row : Fin T.size) (j : Fin m) := T.query row (j.castLE h)
  have hp (row : Fin T.size) : T.pattern row = recoveryLocalSign 0 (p row) := by
    obtain ⟨x, rfl⟩ := T.label_surjective row
    have he : p (T.label x) = s x := by
      funext j
      exact (congrFun (T.label_spec x) (j.castLE h)).trans (recoveryLocalSign_castLE (s x) h j)
    rw [T.label_spec x, he]
  refine ⟨T.size, p, e, T.label, ?_, T.label_surjective, ?_, ?_⟩
  · intro x
    funext j
    exact (congrFun (T.label_spec x) (j.castLE h)).trans (recoveryLocalSign_castLE (s x) h j)
  · intro a b he
    apply T.pattern_injective
    rw [hp a, hp b, he]
  · have he : ternaryQueryMatrix e p = ternaryQueryMatrix T.query T.pattern := by
      ext a b
      have hPower : recoveryExtendPower 0 (T.query a) = e a := by
        funext j
        have hj : j.val < k := j.isLt.trans_le h
        simp only [recoveryExtendPower, Nat.zero_le, Nat.sub_zero, hj, and_self, dite_true, e]
        rfl
      have h := recoveryExtendPower_character 0 (p b) (T.query a)
      rw [hPower, ← hp b] at h
      have hCast := congrArg (fun z : ℤ => (z : ℚ)) h
      simpa only [ternaryQueryMatrix, ternaryCharacter, Matrix.of_apply, Int.cast_prod,
        Int.cast_pow] using hCast
    rw [he]
    exact T.query_unit

end PolynomialSystems

namespace RelativizedClasses

open PolynomialSystems

/-- The physical trimmed bits coincide with the usual packed profile bits. -/
theorem recoveryTrimTable_pattern_bits {X : Type*} {m k : ℕ} {s : X → Fin m → SignType}
    (h : m ≤ k) (T : CompressedSignTable (fun x : X => recoveryLocalSign (k := k) 0 (s x)))
    (row : Fin T.size) (bit : Fin (1 + 2 * m)) :
    let b : Fin (k * 2 + 1) := bit.castLE (by rw [Nat.mul_comm 2 m, Nat.add_comm 1]; omega)
    signMergeActivePayload (recoveryVectorCode recoverySignCode) (T.pattern row) b =
      qeRetainedRowBits ((recoveryTrimTable h T).pattern row) bit := by
  intro b
  by_cases h0 : bit.val = 0
  · simp [signMergeActivePayload, qeRetainedRowBits, b, h0]
  · have hb0 : b.val ≠ 0 := h0
    rw [signMergeActivePayload, dite_eq_right hb0]
    unfold qeRetainedRowBits
    rw [ite_eq_right h0]
    let j : Fin m := ⟨(bit.val - 1) / 2, by have := bit.isLt; omega⟩
    let tag : Fin 2 := ⟨(bit.val - 1) % 2, Nat.mod_lt _ (by decide)⟩
    rw [dite_eq_left j.isLt]
    change recoverySignCode (T.pattern row (j.castLE h)) tag =
      decide ((recoveryTrimTable h T).pattern row j = if tag.val = 0 then .pos else .zero)
    by_cases hz : tag.val = 0 <;> simp [hz, recoverySignCode, recoveryTrimTable]
end RelativizedClasses
