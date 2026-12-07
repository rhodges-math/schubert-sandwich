import SchubertSandwich.AlgebraicAlgorithms.Algebra.ExponentAddressDirectory
import SchubertSandwich.LinearProgramming.Vectors.Search

/-! # The least pivot and monomial comparisons in the resultant directory -/

namespace PolynomialSystems

open LinearProgramming

/-- Test each exponent digit in order, with the dimension as the no-pivot code. -/
def resultantAddressPivot (n base d col : ℕ) : ℕ :=
  firstIdx (fun j => d ≤ col / base ^ j % base) n

/-- The numeric resultant pivot is a coordinate exactly when the exponent has a nonempty excess
set. -/
theorem resultantAddressPivot_lt_iff (n base d col : ℕ) :
    resultantAddressPivot n base d col < n ↔
      (resultantExcessCoordinates (exponentAtAddress (n := n) base col) d).Nonempty := by
  unfold resultantAddressPivot
  rw [firstIdx_lt_iff]
  constructor
  · rintro ⟨j, hj, hd⟩
    exact ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
  · rintro ⟨i, hi⟩
    exact ⟨i.val, i.isLt, (Finset.mem_filter.mp hi).2⟩

/-- When the excess set is nonempty, the numeric pivot is the index selected by the resultant
construction. -/
theorem resultantAddressPivot_eq_pivot (n base d col : ℕ)
    (h : (resultantExcessCoordinates (exponentAtAddress (n := n) base col) d).Nonempty) :
    resultantAddressPivot n base d col =
      (resultantPivot (exponentAtAddress (n := n) base col) d h).val := by
  let x := resultantAddressPivot n base d col
  let y := resultantPivot (exponentAtAddress (n := n) base col) d h
  have hx : x < n := (resultantAddressPivot_lt_iff n base d col).mpr h
  have hFound : d ≤ col / base ^ x % base := firstIdx_spec hx
  apply le_antisymm
  · by_contra! hn
    exact not_of_lt_firstIdx hn (resultantPivot_degree h)
  · let i : Fin n := ⟨x, hx⟩
    have hi : i ∈ resultantExcessCoordinates (exponentAtAddress (n := n) base col) d :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFound⟩
    exact Finset.min'_le _ i hi

end PolynomialSystems

namespace RelativizedClasses.DirectoryNat

open PolynomialSystems Complexity LinearProgramming

/-- Least-pivot search is polynomial in the compact shape and column address. -/
theorem resultantPivotUnary {n base degree col : List Bool → ℕ}
    (hn : UnaryFn n) (hb : DirectoryNat base) (hd : DirectoryNat degree) (hc : DirectoryNat col) :
    UnaryFn (fun x => resultantAddressPivot (n x) (base x) (degree x) (col x)) := by
  have hDigit := exponentDigit (hb.comp pairFst_mem_FP) (hc.comp pairFst_mem_FP) UnaryFn.index
  apply UnaryFn.firstIdx_of_iff hn ((hd.comp pairFst_mem_FP).le hDigit)
  intro z j _
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

/-- Compare two exponent vectors coordinate by coordinate in the address space. -/
theorem exponentLE {n base row col : List Bool → ℕ}
    (hn : UnaryFn n) (hb : DirectoryNat base) (hr : DirectoryNat row) (hc : DirectoryNat col) :
    FPPred (fun x => exponentAtAddress (n := n x) (base x) (row x) ≤
      exponentAtAddress (n := n x) (base x) (col x)) := by
  let hb' := hb.comp pairFst_mem_FP
  have hr' := exponentDigit hb' (hr.comp pairFst_mem_FP) UnaryFn.index
  have hc' := exponentDigit hb' (hc.comp pairFst_mem_FP) UnaryFn.index
  refine (FPPred.forall_lt hn (hr'.le hc')).of_iff (fun x => ?_)
  constructor
  · intro h i
    simpa only [exponentAtAddress_apply, pairFst_pair, pairSnd_pair, List.length_replicate]
      using h i.val i.isLt
  · intro h j hj
    simpa only [exponentAtAddress_apply, pairFst_pair, pairSnd_pair, List.length_replicate]
      using h ⟨j, hj⟩

end RelativizedClasses.DirectoryNat
