import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.SpecializedReadFactors

/-! # Padding each parity-prefix product to a balanced register bank -/

namespace RelativizedClasses

open scoped BigOperators

/-- Each product starts with the endpoint parity and the leading sign of its chain. -/
def sturmPrefixTerm (degrees : List ℕ) (left right : SignType) (factor : ℕ → SignType)
    (negative : Bool) (row term : ℕ) : SignType :=
  if term = 0 then sturmParitySign negative (degrees.getD row 0)
  else if term = 1 then if row % 2 = 0 then left else right
  else if term - 2 < row / 2 then factor (2 * (term - 2) + row % 2) else 1

/-- The endpoint prefix product is the leading sign times the parity sign at the row's degree. -/
theorem sturmPrefixTerm_product {q : ℕ} (degrees : List ℕ) (left right : SignType)
    (factor : ℕ → SignType) (negative : Bool) (row : Fin (2 ^ q)) :
    ((List.range (2 ^ (q + 1))).map (sturmPrefixTerm degrees left right factor negative
      row.val)).prod =
      sturmParitySign negative (degrees.getD row.val 0) * sturmLeadingSign left right factor
        row.val := by
  let f := sturmPrefixTerm degrees left right factor negative row.val
  let n := 2 ^ (q + 1) - 2
  have hN : 2 ^ (q + 1) = n + 1 + 1 := by
    dsimp only [n]
    rw [pow_succ]
    have := Nat.two_pow_pos q
    omega
  have hf0 : f 0 = sturmParitySign negative (degrees.getD row.val 0) := rfl
  have hf1 : f (0 + 1) = (if row.val % 2 = 0 then left else right) := rfl
  have hTail (i : ℕ) : f (i + 1 + 1) =
      if i < row.val / 2 then factor (2 * i + row.val % 2) else 1 := by
    have h0 : i + 1 + 1 ≠ 0 := by omega
    have h1 : i + 1 + 1 ≠ 1 := by omega
    have he : i + 1 + 1 - 2 = i := by omega
    simp only [f, sturmPrefixTerm, ite_eq_right h0, ite_eq_right h1, he]
  have hBound : row.val / 2 ≤ n := by
    have hRow := row.isLt
    have hPos := Nat.two_pow_pos q
    dsimp only [n]
    rw [pow_succ]
    omega
  have hprod :
      (∏ i ∈ Finset.range n, if i < row.val / 2 then factor (2 * i + row.val % 2) else 1) =
        ∏ i ∈ Finset.range (row.val / 2), factor (2 * i + row.val % 2) := by
    calc
      _ = ∏ i ∈ Finset.range (row.val / 2), (if i < row.val / 2 then factor (2 * i + row.val %
        2) else 1) := by
        symm
        apply Finset.prod_subset (Finset.range_mono hBound)
        intro i _ h
        exact ite_eq_right (fun hi => h (Finset.mem_range.mpr hi))
      _ = _ := Finset.prod_congr rfl (fun i hi => ite_eq_left (Finset.mem_range.mp hi))
  rw [hN, ← List.prod_toFinset f List.nodup_range, List.toFinset_range, Finset.prod_range_succ',
    Finset.prod_range_succ']
  change ((∏ i ∈ Finset.range n, f (i + 1 + 1)) * f (0 + 1)) * f 0 = _
  have hAligned := Finset.prod_congr (s₁ := Finset.range n) rfl (fun i _ => hTail i)
  rw [hAligned, hprod, hf0, hf1, sturmLeadingSign]
  ac_rfl

end RelativizedClasses
