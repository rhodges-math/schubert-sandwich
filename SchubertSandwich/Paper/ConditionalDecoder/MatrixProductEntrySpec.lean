import SchubertSandwich.Paper.ConditionalDecoder.MatrixProductEntries

/-! # Algebraic correctness of the ordered scalar matrix accumulator -/

noncomputable section

namespace Sandwich

open Complexity Encodings

private theorem chartSumOfEntries_spec {ι : Type*} {n : ℕ} (terms : Fin n → RationalWireExpr ι)
    (entry : ℕ → List Bool) (index : ι → ℕ) (c : ℕ) (hc : ∀ i, index i < c)
    (hentry : ∀ i : Fin n, entry i.val = (terms i).chartWord index)
    (hvalid : ∀ i, (terms i).Valid Set.univ 4) (hcost : ∀ i, (terms i).gates ≤ 3) :
    chartTableRun (fun e => chartBinaryWord e .add) (chartLiteralWord (chartRationalWord 0))
      c.bits (chartExpressionTable n entry) (List.replicate (chartBundleBudget c 1 (4 * n +
        1) 4) true) =
      (scalarWireSum (List.ofFn terms)).chartWord index := by
  rw [chartExpressionTable_spec entry _ hentry]
  have fit : ∀ t ∈ List.ofFn terms, t.Valid Set.univ 4 := by
    rintro _ hi
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hi
    exact hvalid i
  have cost : ∀ t ∈ List.ofFn terms, t.gates ≤ 3 := by
    rintro _ hi
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hi
    exact hcost i
  have hsum := chartScalarSum_code (List.ofFn terms) c 3 index hc Set.univ fit cost
  have hmap : (List.ofFn terms).map (fun t => t.chartWord index) =
      List.ofFn (fun i => (terms i).chartWord index) := List.map_ofFn
  rw [hmap, List.length_ofFn, show 3 + 1 = (4 : ℕ) from rfl] at hsum
  exact hsum

/-- The selected sum has exactly the typed product's real or imaginary output. -/
theorem chartMatrixProductEntry_spec {ι : Type*} {n : ℕ} (p q : MatrixWires ι n)
    (index : ι → ℕ) (coordinates : ℕ) (hindex : ∀ i, index i < coordinates)
    (lits : RationalProgramLiterals (p.merge q).program) (i j : Fin n) (imaginary : Bool) :
    let order := ((chartMatrixOrder n).sumCongr (chartMatrixOrder n)).trans finSumFinEquiv
    let table := chartWireTable (p.merge q) order index lits
    let g := (p.merge q).program.size
    let A := MatrixWires.saved (p.merge q) Sum.inl
    let B := MatrixWires.saved (p.merge q) Sum.inr
    chartMatrixProductEntry n coordinates (coordinates + g) i.val j.val imaginary (pairSnd table) =
      (complexScalar imaginary ((A.product B) i j)).chartWord (chartSegmentCoordinate coordinates
        index) := by
  let order := ((chartMatrixOrder n).sumCongr (chartMatrixOrder n)).trans finSumFinEquiv
  let table := chartWireTable (p.merge q) order index lits
  let g := (p.merge q).program.size
  let A := MatrixWires.saved (p.merge q) Sum.inl
  let B := MatrixWires.saved (p.merge q) Sum.inr
  let terms (k : Fin n) := complexScalar imaginary ((A i k).mul (B k j))
  let entry (k : ℕ) := chartMatrixProductTerm n coordinates (coordinates + g)
    i.val j.val k imaginary (pairSnd table)
  let coord : ι ⊕ Fin g → ℕ := chartSegmentCoordinate coordinates index
  have hfit (s : ι ⊕ Fin g) : coord s < coordinates + g := by
    rcases s with s | s
    · exact (hindex s).trans_le (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left s.isLt _
  have hterm (k : Fin n) : entry k.val = (terms k).chartWord coord :=
    chartMatrixProductTerm_spec p q index coordinates hindex lits i j k imaginary
  have hvalid (k : Fin n) : (terms k).Valid Set.univ 4 := by
    cases imaginary <;> exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  have hcost (k : Fin n) : (terms k).gates ≤ 3 := by
    cases imaginary <;> exact (by decide : 3 ≤ 3)
  have hcalc := chartSumOfEntries_spec terms entry coord (coordinates + g) hfit hterm hvalid hcost
  change chartTableRun (fun e => chartBinaryWord e .add) (chartLiteralWord (chartRationalWord 0))
    (coordinates + g).bits (chartExpressionTable n entry)
    (List.replicate (chartBundleBudget (coordinates + g) 1 (4 * n + 1) 4) true) =
    (complexScalar imaginary ((A.product B) i j)).chartWord coord
  rw [hcalc]
  apply congrArg (fun e : RationalWireExpr (ι ⊕ Fin g) => e.chartWord coord)
  unfold MatrixWireExpr.product
  rw [complexScalar_sum, List.map_ofFn]
  rfl

end Sandwich
