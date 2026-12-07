import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Construction.Vector
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.TernaryAppend

/-! # Concatenated payloads retain ascending coordinate addresses -/

namespace RelativizedClasses

open PolynomialSystems

/-- Encoding a concatenated vector places the first vector's two-bit records before the second
vector's records. -/
theorem recoveryVectorCode_append {A : Type*} {m n : ℕ} (code : A → Fin 2 → Bool)
    (v : Fin m → A) (w : Fin n → A) (b : Fin (m * 2 + n * 2)) :
    let total := b.cast (Nat.add_mul m n 2).symm
    recoveryVectorCode code (ternaryQueryAppend v w) total =
      if h : b.val < m * 2 then recoveryVectorCode code v ⟨b.val, h⟩
      else recoveryVectorCode code w ⟨b.val - m * 2, by have := b.isLt; omega⟩ := by
  intro total
  unfold recoveryVectorCode
  by_cases h : b.val < m * 2
  · rw [dite_eq_left h]
    have hd : b.val / 2 < m := (Nat.div_lt_iff_lt_mul (by decide)).mpr h
    let i : Fin m := ⟨b.val / 2, hd⟩
    change code (ternaryQueryAppend v w ⟨b.val / 2, _⟩) _ = code (v i) _
    rw [show (⟨b.val / 2, _⟩ : Fin (m + n)) = i.castAdd n from Fin.ext rfl]
    simp only [ternaryQueryAppend, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd,
      Sum.elim_inl]
    rfl
  · rw [dite_eq_right h]
    have hb := b.isLt
    let i : Fin n := ⟨(b.val - m * 2) / 2, by omega⟩
    have hd : b.val / 2 = m + i.val := by dsimp only [i]; omega
    have hm : b.val % 2 = (b.val - m * 2) % 2 := by omega
    let tag : Fin 2 := ⟨b.val % 2, Nat.mod_lt _ (by decide)⟩
    let tag' : Fin 2 := ⟨(b.val - m * 2) % 2, Nat.mod_lt _ (by decide)⟩
    change code (ternaryQueryAppend v w ⟨b.val / 2, _⟩) tag = code (w i) tag'
    rw [show (⟨b.val / 2, _⟩ : Fin (m + n)) = i.natAdd m from Fin.ext hd,
      show tag = tag' from Fin.ext hm]
    simp only [ternaryQueryAppend, Function.comp_apply, finSumFinEquiv_symm_apply_natAdd,
      Sum.elim_inr]

/-- The tensor payload encodes the two adjacent vectors as one concatenated coordinate vector. -/
theorem recoveryTensorEncoding_vector {A : Type*} {k : ℕ} (code : A → Fin 2 → Bool)
    (v w : Fin k → A) (b : Fin (k * 2 + k * 2 + 1)) :
    let total := b.cast (congrArg (· + 1) (Nat.add_mul k k 2).symm)
    signMergeTensorEncoding (recoveryVectorCode code) (recoveryVectorCode code) (Sum.elim v w) b =
      signMergeActivePayload (recoveryVectorCode code) (ternaryQueryAppend v w) total := by
  intro total
  by_cases hb : b.val = 0
  · simp [hb, signMergeTensorEncoding, signMergeActivePayload, total]
  · have he : total.val ≠ 0 := hb
    rw [signMergeTensorEncoding, dite_eq_right hb, signMergeActivePayload, dite_eq_right he]
    let bb : Fin (k * 2 + k * 2) := ⟨b.val - 1, by have := b.isLt; omega⟩
    change (if h : b.val ≤ k * 2 then recoveryVectorCode code (Sum.elim v w ∘ Sum.inl) ⟨_, _⟩
      else recoveryVectorCode code (Sum.elim v w ∘ Sum.inr) ⟨_, _⟩) =
      recoveryVectorCode code (ternaryQueryAppend v w) (bb.cast (Nat.add_mul k k 2).symm)
    rw [recoveryVectorCode_append]
    have hiff : b.val ≤ k * 2 ↔ bb.val < k * 2 := by dsimp only [bb]; omega
    by_cases hLeft : b.val ≤ k * 2
    · rw [dite_eq_left hLeft, dite_eq_left (hiff.mp hLeft)]
      rfl
    · rw [dite_eq_right hLeft, dite_eq_right (fun h => hLeft (hiff.mpr h))]
      congr 1
      apply Fin.ext
      dsimp only [bb]
      omega

end RelativizedClasses
