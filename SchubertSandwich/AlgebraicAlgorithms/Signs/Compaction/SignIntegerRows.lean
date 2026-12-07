import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Construction.SignRankChanges
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignPrefixInteger
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Construction.QueryCompression

/-! # Integer independent-row flags for a compressed sign table -/

namespace RelativizedClasses

open Matrix Polynomial PolynomialSystems

private theorem gram_natAbs_le {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (W : ℕ)
    (h : ∀ i j, (B i j).natAbs ≤ 2 ^ W) (i j : Fin m) :
    ((B.transpose * B) i j).natAbs ≤ 2 ^ (m + 2 * W) := by
  rw [Matrix.mul_apply]
  refine (intMagnitudeMeasure.weight_sum_le _ _).trans ?_
  simp only [Matrix.transpose_apply, intMagnitudeMeasure]
  calc
    _ ≤ ∑ _ : Fin m, (2 : ℕ) ^ (2 * W) := Finset.sum_le_sum fun k _ => by
      rw [Int.natAbs_mul, two_mul, pow_add]
      exact Nat.mul_le_mul (h k i) (h k j)
    _ = m * 2 ^ (2 * W) := by simp
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

private theorem gramLeadingCoeff_fits {q m W : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ i j, (B i j).natAbs ≤ 2 ^ W)
    (hbits : (m + (m + 2 * W) + 1) * m + 1 < 2 ^ q) :
    signedWordFits (2 ^ q) (B.transpose * B).charpolyRev.leadingCoeff := by
  let G := B.transpose * B
  apply signedWordFits_of_abs_le hbits
  have hn : G.charpolyRev.natDegree ≤ m := PolynomialSystems.Berkowitz.revDegree_le G
  change |G.charpolyRev.coeff G.charpolyRev.natDegree| ≤ _
  rw [PolynomialSystems.Berkowitz.revCoeff_eq G hn, ← Int.natCast_natAbs]
  exact_mod_cast charpoly_coeff_natAbs_le G (m + 2 * W) (gram_natAbs_le B W hB) _

/-- Masked columns and rows beyond the current prefix require no storage of large coefficients. -/
theorem signRetainedRows_integer {q m W : ℕ} (h : m + 1 ≤ 2 ^ q)
    (A : Matrix (Fin m) (Fin m) ℤ) (keep : Fin (2 ^ q) → Bool)
    (hA : ∀ i j, (A i j).natAbs ≤ 2 ^ W)
    (hbits : (m + (m + 2 * W) + 1) * m + 1 < 2 ^ q) (i : Fin (2 ^ q)) :
    let hm := (Nat.le_succ m).trans h
    let B (k : ℕ) := (integerSignPrefix A (keep ∘ Fin.castLE hm) k).map (Int.castRingHom ℚ)
    (signRetainedRows q m).circuit.eval
      (signPrefixInputs (integerMatrixWord hm A) keep) i =
    if i.val < m then decide ((B i.val).rank ≠ (B (i.val + 1)).rank) else false := by
  intro hm B
  let rank (k : Fin (2 ^ q)) := (B k.val).rank
  have hBound (k : Fin (2 ^ q)) : rank k < 2 ^ q :=
    (Matrix.rank_le_width _).trans_lt (Nat.lt_of_succ_le h)
  have hCoeff (k : Fin (2 ^ q)) :=
    gramLeadingCoeff_fits (integerSignPrefix A (keep ∘ Fin.castLE hm) k.val)
      (integerSignPrefix_natAbs_le A (keep ∘ Fin.castLE hm) k.val W hA) hbits
  have hMasks (k b : Fin (2 ^ q)) :=
    signPrefixRankMasks_integer h A keep k b (hCoeff k)
  rw [signRetainedRows_evalRanks h _ rank hBound hMasks]
  by_cases hi : i.val < m
  · rw [dite_eq_left hi, ite_eq_left hi]
  · rw [dite_eq_right hi, ite_eq_right hi]

private theorem queryPrefix_rank_mono {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    Monotone fun k => (queryPrefixMatrix A k).rank := by
  intro k l hk
  let E : Matrix (Fin m) (Fin m) ℚ := diagonal fun i => if i.val < k then 1 else 0
  have hE : queryPrefixMatrix A k = E * queryPrefixMatrix A l := by
    ext i j
    simp only [E, Matrix.diagonal_mul, queryPrefixMatrix, Matrix.of_apply]
    by_cases hi : i.val < k
    · simp only [hi, hi.trans_le hk, ite_true, one_mul]
    · simp only [hi, ite_false, zero_mul]
  change (queryPrefixMatrix A k).rank ≤ (queryPrefixMatrix A l).rank
  rw [hE]
  exact Matrix.rank_mul_le_right _ _

private theorem queryPrefix_columnMask_rank {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (keep : Fin m → Bool) (k : ℕ) :
    ((integerSignPrefix A keep k).map (Int.castRingHom ℚ)).rank =
      (((integerSignPrefix A keep k).map (Int.castRingHom ℚ)).submatrix id
        (Subtype.val : {j // keep j = true} → Fin m)).rank := by
  let B := (integerSignPrefix A keep k).map (Int.castRingHom ℚ)
  let C := B.submatrix id (Subtype.val : {j // keep j = true} → Fin m)
  have hCol (j : {j // keep j = true}) : C.col j = B.col j.val := rfl
  have hZero (j : Fin m) (hj : ¬ keep j = true) : B.col j = 0 := by
    funext i
    change (Int.castRingHom ℚ) (if i.val < k ∧ keep j = true then A i j else 0) = 0
    rw [ite_eq_right (fun h : i.val < k ∧ keep j = true => hj h.2), map_zero]
  rw [← Matrix.rank_transpose, ← Matrix.rank_transpose C,
    Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  have he : Submodule.span ℚ (Set.range B.col) = Submodule.span ℚ (Set.range C.col) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      by_cases hj : keep j = true
      · rw [← hCol ⟨j, hj⟩]
        exact Submodule.subset_span (Set.mem_range_self (f := C.col) ⟨j, hj⟩)
      · rw [hZero j hj]
        exact Submodule.zero_mem _
    · apply Submodule.span_mono
      rintro _ ⟨j, rfl⟩
      rw [hCol]
      exact Set.mem_range_self j.val
  change Module.finrank ℚ (Submodule.span ℚ (Set.range B.col)) =
    Module.finrank ℚ (Submodule.span ℚ (Set.range C.col))
  exact congrArg (fun S : Submodule ℚ (Fin m → ℚ) => Module.finrank ℚ S) he

/-- Read the canonical basis of the candidate matrix after the unoccupied columns are removed. -/
theorem signRetainedRows_occupied {q m n W : ℕ} (h : m + 1 ≤ 2 ^ q)
    (A : Matrix (Fin m) (Fin m) ℤ) (keep : Fin (2 ^ q) → Bool)
    (columns : Fin n ≃ {j : Fin m // keep (Fin.castLE ((Nat.le_succ m).trans h) j) = true})
    (hA : ∀ i j, (A i j).natAbs ≤ 2 ^ W)
    (hbits : (m + (m + 2 * W) + 1) * m + 1 < 2 ^ q) (i : Fin (2 ^ q)) :
    let hm := (Nat.le_succ m).trans h
    let chosen : Fin n → Fin m := Subtype.val ∘ columns
    (signRetainedRows q m).circuit.eval
      (signPrefixInputs (integerMatrixWord hm A) keep) i =
    if hi : i.val < m then
      @decide (retainQueryRow ((A.map (Int.castRingHom ℚ)).submatrix id chosen)
        ⟨i.val, hi⟩) (Classical.propDecidable _)
    else false := by
  classical
  intro hm chosen
  rw [signRetainedRows_integer h A keep hA hbits]
  by_cases hi : i.val < m
  · rw [ite_eq_left hi, dite_eq_left hi]
    have hRank (k : ℕ) :
        ((integerSignPrefix A (keep ∘ Fin.castLE hm) k).map (Int.castRingHom ℚ)).rank =
        (queryPrefixMatrix ((A.map (Int.castRingHom ℚ)).submatrix id chosen) k).rank := by
      rw [queryPrefix_columnMask_rank]
      symm
      have he : queryPrefixMatrix ((A.map (Int.castRingHom ℚ)).submatrix id chosen) k =
          (((integerSignPrefix A (keep ∘ Fin.castLE hm) k).map (Int.castRingHom ℚ)).submatrix id
            (Subtype.val : {j : Fin m // keep (Fin.castLE hm j) = true} → Fin m)).submatrix
            id columns := by
        ext a b
        simp only [queryPrefixMatrix, Matrix.of_apply, Matrix.submatrix_apply, id_eq,
          Matrix.map_apply, integerSignPrefix, Function.comp_apply, chosen, (columns b).property,
          and_true]
        split
        · rfl
        · exact (map_zero _).symm
      rw [he]
      exact Matrix.rank_submatrix _ (Equiv.refl _) columns
    rw [hRank, hRank]
    let C := (A.map (Int.castRingHom ℚ)).submatrix id chosen
    have hmono : (queryPrefixMatrix C i.val).rank ≤ (queryPrefixMatrix C (i.val + 1)).rank :=
      queryPrefix_rank_mono C (Nat.le_succ i.val)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, retainQueryRow_iff_queryPrefixRank]
    exact ⟨fun hne => lt_of_le_of_ne hmono hne, ne_of_lt⟩
  · rw [ite_eq_right hi, dite_eq_right hi]

end RelativizedClasses
