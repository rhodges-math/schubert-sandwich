import SchubertSandwich.SchubertPolynomials.Products.SignedFiniteExtraction
import SchubertSandwich.SchubertPolynomials.Divided.SignedPathExpansion

/-! # Integer structure constants as signed path counts

Expanding the two staircase constructions and the extraction word gives one
term per triple of bounded branch words. Constant-term extraction counts
the positive zero-exponent paths and subtracts the negative ones.
-/

namespace SchubertPolynomial

open FinitaryPerm
open scoped Classical BigOperators

private theorem structurePath_pair_sum {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (first : Fin (coefficientDDWord (u⁻¹ * Fin.revPerm)).length → Fin (2 * n + 1))
    (second : Fin (coefficientDDWord (v⁻¹ * Fin.revPerm)).length → Fin (2 * n + 1)) :
    finiteWordDividedDifference ℤ (coefficientDDWord w).reverse
      (monomialPathPolynomial ℤ (runMonomialPath (coefficientDDWord (u⁻¹ * Fin.revPerm))
        (fun i => n - 1 - i.val) first) *
      monomialPathPolynomial ℤ (runMonomialPath (coefficientDDWord (v⁻¹ * Fin.revPerm))
        (fun i => n - 1 - i.val) second)) =
      ∑ last : Fin (coefficientDDWord w).length → Fin (2 * n + 1),
        monomialPathPolynomial ℤ (structurePathResult u v w (first, second, last)) := by
  cases hfirst : runMonomialPath (coefficientDDWord (u⁻¹ * Fin.revPerm))
      (fun i => n - 1 - i.val) first with
  | none => simp [structurePathResult, hfirst, monomialPathPolynomial]
  | some firstState =>
      cases hsecond : runMonomialPath (coefficientDDWord (v⁻¹ * Fin.revPerm))
          (fun i => n - 1 - i.val) second with
      | none => simp [structurePathResult, hfirst, hsecond, monomialPathPolynomial]
      | some secondState =>
          rcases firstState with ⟨firstSign, a⟩
          rcases secondState with ⟨secondSign, b⟩
          have ha : ∀ i, a i ≤ n - 1 :=
            runMonomialPath_exponents_le _ _ first firstSign a
              (fun i => Nat.sub_le _ _) hfirst
          have hb : ∀ i, b i ≤ n - 1 :=
            runMonomialPath_exponents_le _ _ second secondSign b
              (fun i => Nat.sub_le _ _) hsecond
          have hab : ∀ i, (a + b) i ≤ 2 * n + 1 := by
            intro i
            have := ha i
            have := hb i
            change a i + b i ≤ 2 * n + 1
            omega
          have hexp := finiteWordDividedDifference_path_sum
            (R := ℤ) (coefficientDDWord w) (a + b) hab
          have hstate (last : Fin (coefficientDDWord w).length → Fin (2 * n + 1)) :
              monomialPathPolynomial ℤ (structurePathResult u v w (first, second, last)) =
                if Bool.xor firstSign secondSign then
                  -monomialPathPolynomial ℤ (runMonomialPath (coefficientDDWord w) (a + b) last)
                else monomialPathPolynomial ℤ
                  (runMonomialPath (coefficientDDWord w) (a + b) last) := by
            simpa [structurePathResult, hfirst, hsecond] using
              monomialPathPolynomial_signed_bind (R := ℤ) (Bool.xor firstSign secondSign)
                (runMonomialPath (coefficientDDWord w) (a + b) last)
          rw [monomialPathPolynomial_mul]
          simp_rw [hstate]
          change finiteWordDividedDifference ℤ (coefficientDDWord w).reverse
            (if Bool.xor firstSign secondSign then -exponentVectorMonomial ℤ (a + b)
             else exponentVectorMonomial ℤ (a + b)) = _
          by_cases hsign : Bool.xor firstSign secondSign = true
          · rw [ite_eq_left hsign, map_neg, hexp]
            simp only [ite_eq_left hsign]
            rw [Finset.sum_neg_distrib]
          · rw [ite_eq_right hsign, hexp]
            simp only [ite_eq_right hsign]

/-- A finite Schubert product extraction is the sum of its three-stage path polynomials. -/
theorem finiteSchubert_product_path_sum {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    finiteWordDividedDifference ℤ (coefficientDDWord w).reverse
        (finiteSchubert ℤ n u * finiteSchubert ℤ n v) =
      ∑ choices : StructurePathChoices u v w,
        monomialPathPolynomial ℤ (structurePathResult u v w choices) := by
  have hbound (i : Fin n) : n - 1 - i.val ≤ 2 * n + 1 := by omega
  rw [finiteSchubert_eq_coefficientDDWord, finiteSchubert_eq_coefficientDDWord,
    finiteWordDividedDifference_path_sum _ _ hbound,
    finiteWordDividedDifference_path_sum _ _ hbound]
  simp only [Finset.sum_mul_sum, map_sum, Fintype.sum_prod_type]
  simp_rw [structurePath_pair_sum]

private theorem positive_path_card {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    (∑ choices : StructurePathChoices u v w,
        if structurePathResult u v w choices = some (false, 0) then (1 : ℤ) else 0) =
      Fintype.card {choices : StructurePathChoices u v w //
        positiveStructurePath u v w choices = true} := by
  have hcard := Fintype.card_congr (Equiv.subtypeEquivRight
    (fun choices : StructurePathChoices u v w =>
      show positiveStructurePath u v w choices = true ↔
          structurePathResult u v w choices = some (false, 0) by
        simp only [positiveStructurePath, decide_eq_true_eq]))
  rw [hcard, Fintype.card_subtype]
  exact Finset.sum_boole _ _

private theorem negative_path_card {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    (∑ choices : StructurePathChoices u v w,
        if structurePathResult u v w choices = some (true, 0) then (1 : ℤ) else 0) =
      Fintype.card {choices : StructurePathChoices u v w //
        negativeStructurePath u v w choices = true} := by
  have hcard := Fintype.card_congr (Equiv.subtypeEquivRight
    (fun choices : StructurePathChoices u v w =>
      show negativeStructurePath u v w choices = true ↔
          structurePathResult u v w choices = some (true, 0) by
        simp only [negativeStructurePath, decide_eq_true_eq]))
  rw [hcard, Fintype.card_subtype]
  exact Finset.sum_boole _ _

/-- Every supported integer Schubert structure constant is a difference
of two bounded path counts. -/
theorem structureConst_eq_signed_path_count {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    structureConst (ofFinite n u) (ofFinite n v) (ofFinite n w) =
      (Fintype.card {choices : StructurePathChoices u v w //
        positiveStructurePath u v w choices = true} : ℤ) -
      Fintype.card {choices : StructurePathChoices u v w //
        negativeStructurePath u v w choices = true} := by
  rw [structureConst_eq_finite_extraction, finiteSchubert_product_path_sum, map_sum]
  simp_rw [constantCoeff_monomialPathPolynomial]
  rw [Finset.sum_sub_distrib, positive_path_card, negative_path_card]

end SchubertPolynomial
