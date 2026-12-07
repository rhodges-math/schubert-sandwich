import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.FactorRouting

/-! # Summing the squares of the active constraint polynomials -/

namespace RelativizedClasses

open Complexity
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The first two factors read the same constraint. A zero first factor
suppresses padding, while the objective in source slot zero is skipped. -/
def activeSquaresFactor (q rows output term factor bit : ℕ) : AddressedGate :=
  if factor < 2 then
    if output = 0 ∧ term < rows then .copy ((term + 1) * (2 ^ q * 2 ^ q) + bit)
    else .constant false
  else .constant (decide (bit = 0))

/-- The circuit bank that squares the polynomials in the selected stationarity rows. -/
abbrev activeSquaresBank (source : LayerSchedule) (q rows : ℕ) : LayerSchedule :=
  polynomialProductSums source q (polynomialProductFactorRoute q (activeSquaresFactor q rows))

/-- The source directory and row count determine the active-squares bank directory. -/
theorem activeSquaresBank_directory {source : List Bool → LayerSchedule} {q rows : List Bool → ℕ}
    (hsource : LayerDirectory source) (hq : UnaryFn q) (hr : DirectoryNat rows) :
    LayerDirectory (fun x => activeSquaresBank (source x) (q x) (rows x)) := by
  let N := DirectoryNat.twoPow hq
  apply polynomialProductSumsDirectory hsource hq
  apply polynomialProductFactorDirectory hq
  intro shape out term factor bit hshape ho ht hf hi
  let W := (N.mul N).comp hshape
  exact .branch (hf.lt (.constant 2))
    (.branch ((ho.eq (.constant 0)).and (ht.lt (hr.comp hshape)))
      (.copy (((ht.add (.constant 1)).mul W).add hi)) (.constant false))
    (.test (hi.eq (.constant 0)))

private noncomputable def activeSquaresValue {q rows : ℕ}
    (p : Fin rows → (Word q)[X]) (o t j : ℕ) : (Word q)[X] :=
  if j < 2 then if h : o = 0 ∧ t < rows then p ⟨t, h.2⟩ else 0 else 1

private theorem activeSquaresFactors_mul {q rows : ℕ} (hq : 0 < q)
    (p : Fin rows → (Word q)[X]) (t : ℕ) :
    (∏ j ∈ Finset.range (2 ^ q), activeSquaresValue p 0 t j) =
      if h : t < rows then (p ⟨t, h⟩) ^ 2 else 0 := by
  let f := activeSquaresValue p 0 t
  have hRange : Finset.range 2 ⊆ Finset.range (2 ^ q) := Finset.range_subset_range.2
    (show 2 ^ 1 ≤ 2 ^ q from Nat.pow_le_pow_right (by decide) hq)
  have hProd := Finset.prod_subset hRange (f := f) (fun j _ h => by
    have h' : ¬ j < 2 := fun h' => h (Finset.mem_range.2 h')
    simp only [f, activeSquaresValue, ite_eq_right h'])
  rw [show (∏ j ∈ Finset.range (2 ^ q), activeSquaresValue p 0 t j) =
    ∏ j ∈ Finset.range 2, f j from hProd.symm]
  change (∏ j ∈ Finset.range (1 + 1), f j) = _
  rw [Finset.prod_range_succ, Finset.prod_range_one]
  by_cases ht : t < rows <;>
    simp [f, activeSquaresValue, ht, pow_two]

/-- The terminal coefficient prefix is the sum of the constraint squares. -/
theorem activeSquaresBank_contents {q rows : ℕ} (hq : 0 < q) (hr : rows ≤ 2 ^ q)
    (source : LayerSchedule) (input : Fin source.literalCount → Bool)
    (p : Fin rows → (Word q)[X])
    (hRead : ∀ (j : Fin rows) (bit : Fin (2 ^ q * 2 ^ q)),
      source.contents input source.depth ((j.val + 1) * (2 ^ q * 2 ^ q) + bit.val) =
        polynomialPrefixBits (p j) bit)
    (bit : Fin (2 ^ q * 2 ^ q)) :
    let C := activeSquaresBank source q rows
    C.contents input C.depth bit.val = polynomialPrefixBits (∑ i, (p i) ^ 2) bit := by
  intro C
  have hFactor (o term j : Fin (2 ^ q)) (k : Fin (2 ^ q * 2 ^ q)) :
      (activeSquaresFactor q rows o.val term.val j.val k.val).eval (source.contents input
        source.depth) =
        polynomialPrefixBits (activeSquaresValue p o.val term.val j.val) k := by
    unfold activeSquaresFactor activeSquaresValue
    by_cases hj : j.val < 2
    · rw [ite_eq_left hj, ite_eq_left hj]
      by_cases ht : o.val = 0 ∧ term.val < rows
      · rw [ite_eq_left ht, dite_eq_left ht, AddressedGate.eval]
        exact hRead ⟨term.val, ht.2⟩ k
      · rw [ite_eq_right ht, dite_eq_right ht, AddressedGate.eval, polynomialPrefixBits_zero]
    · rw [ite_eq_right hj, ite_eq_right hj, AddressedGate.eval, polynomialPrefixBits_one]
  have h := polynomialProductSums_routedContents input (activeSquaresValue p) hFactor
    (⟨0, Nat.two_pow_pos _⟩ : Fin (2 ^ q)) bit
  change C.contents input C.depth (0 * (densePolynomialSumBank q q).width + bit.val) =
    polynomialPrefixBits (∑ term : Fin (2 ^ q),
      ∏ j ∈ Finset.range (2 ^ q), activeSquaresValue p 0 term.val j) bit at h
  simp only [Nat.zero_mul, Nat.zero_add] at h
  refine h.trans (congrArg (fun f => polynomialPrefixBits f bit) ?_)
  simp_rw [activeSquaresFactors_mul hq]
  let value (t : ℕ) := if h : t < rows then (p ⟨t, h⟩) ^ 2 else 0
  have hRows : (∑ i : Fin rows, value i.val) = ∑ i : Fin rows, (p i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [value, dite_eq_left i.isLt]
  rw [← hRows]
  change ∑ t : Fin (2 ^ q), value t.val = ∑ i : Fin rows, value i.val
  rw [Fin.sum_univ_eq_sum_range value (2 ^ q), Fin.sum_univ_eq_sum_range value rows]
  symm
  exact Finset.sum_subset (Finset.range_subset_range.2 hr) (fun j _ h =>
    dite_eq_right (fun h' => h (Finset.mem_range.2 h')))

end RelativizedClasses
