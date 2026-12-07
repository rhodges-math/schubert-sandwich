import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Polynomial.PencilDegree
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.GridMagnitude
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Symbolic.AddressBounds

/-! # Exact magnitude and degree of a padded Sylvester Gram pencil -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial Matrix

private abbrev Flat (b : ℕ) := MvPolynomial (Fin b) ℤ

private theorem sylvester_entry_property {K : Type*} [CommRing K]
    (f g : Polynomial K) (m n : ℕ) (P : K → Prop) (h0 : P 0)
    (hf : ∀ k, P (f.coeff k)) (hg : ∀ k, P (g.coeff k))
    (i j : Fin (m + n)) : P (f.sylvester g m n i j) := by
  induction j using Fin.addCases <;>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]
  all_goals split
  · exact hg _
  · exact h0
  · exact hf _
  · exact h0

/-- The flattened pencil's entries, determinant and grid evaluations fit
one interpolation budget even when the specified orders pad the inputs. -/
theorem sylvesterGramPencil_fits {b m n C B W I base : ℕ}
    (f g : Polynomial (Flat b)) (hb : 1 < base) (hmn : m + n ≤ C)
    (hSize : WithinExponent I C)
    (hDegree : (C + 1) * max 1 (2 * B) < base)
    (hF : (mvTotalDegreeMeasure (Fin b) ℤ).polyCoeffDegree f ≤ B)
    (hG : (mvTotalDegreeMeasure (Fin b) ℤ).polyCoeffDegree g ≤ B)
    (hFW : ((intMagnitudeMeasure.mvCoefficients (Fin b)).polyCoefficients).weight f ≤ 2 ^ W)
    (hGW : ((intMagnitudeMeasure.mvCoefficients (Fin b)).polyCoefficients).weight g ≤ 2 ^ W) :
    let A := f.sylvester g m n
    let pencil := flattenedCharPencil (A.transpose * A)
    let count := base ^ (b + 1)
    let bits := sturmTaggedSampleBits C (I + 2 * W + 1) count
    (∀ i j, (pencil i j).totalDegree < base) ∧ pencil.det.totalDegree < base ∧
      (∀ i : Fin count, |(radixMatrixSample base pencil (i.val : ℤ)).det| ≤ 2 ^ bits) := by
  intro A pencil count bits
  let D := mvTotalDegreeMeasure (Fin b) ℤ
  let M := intMagnitudeMeasure.mvCoefficients (Fin b)
  let M' := intMagnitudeMeasure.mvCoefficients (Fin (b + 1))
  let G := A.transpose * A
  let E := I + 2 * W + 1
  have hAD (i j : Fin (m + n)) : (A i j).totalDegree ≤ B :=
    sylvester_entry_property f g m n (fun p => p.totalDegree ≤ B) (by simp)
      (fun k => (D.polyCoeff_degree_le f k).trans hF)
      (fun k => (D.polyCoeff_degree_le g k).trans hG) i j
  have hAW (i j : Fin (m + n)) : M.weight (A i j) ≤ 2 ^ W :=
    sylvester_entry_property f g m n (fun p => M.weight p ≤ 2 ^ W) (by
      rw [M.weight_zero]; exact Nat.zero_le _)
      (fun k => (M.polyWeight_coeff_le f k).trans hFW)
      (fun k => (M.polyWeight_coeff_le g k).trans hGW) i j
  have hGD (i j : Fin (m + n)) : (G i j).totalDegree ≤ 2 * B := by
    change (∑ k, A k i * A k j).totalDegree ≤ _
    apply totalDegree_finsetSum_le
    intro k _
    rw [Nat.two_mul]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (hAD k i) (hAD k j))
  have hGW' (i j : Fin (m + n)) : WithinExponent (I + 2 * W) (M.weight (G i j)) := by
    change WithinExponent (I + 2 * W) (M.weight (∑ k, A k i * A k j))
    have hTerm (k : Fin (m + n)) : M.weight (A k i * A k j) ≤ (2 ^ W) ^ 2 := by
      rw [pow_two]
      exact (M.weight_mul _ _).trans (Nat.mul_le_mul (hAW k i) (hAW k j))
    have hCap : WithinExponent (I + 2 * W) ((m + n) * (2 ^ W) ^ 2) :=
      ((hSize.narrow hmn).mul ((show WithinExponent W (2 ^ W) from le_rfl).pow 2)).mono (by omega)
    apply hCap.narrow
    exact (M.weight_sum_le _ _).trans (by
      calc
        _ ≤ ∑ _ : Fin (m + n), ((2 : ℕ) ^ W) ^ 2 := Finset.sum_le_sum (fun k _ => hTerm k)
        _ = _ := by simp)
  have hEntry (i j : Fin (m + n)) : WithinExponent E (M'.weight (pencil i j)) := by
    change WithinExponent E (M'.weight (flattenedCharPencil G i j))
    rw [flattenedCharPencil_apply]
    have hX : M'.weight (if i = j then X 0 else 0) ≤ 1 := by
      split
      · exact (intMagnitudeMeasure.mvWeight_X _).le
      · rw [M'.weight_zero]
        decide
    have hG' : M'.weight (rename Fin.succ (G i j)) ≤ 2 ^ (I + 2 * W) :=
      (intMagnitudeMeasure.mvWeight_rename_le _ _).trans (hGW' i j)
    apply (WithinExponent.succ hG').narrow
    exact (M'.weight_sub_le _ _).trans (by
      simpa only [Nat.add_comm 1] using Nat.add_le_add hX le_rfl)
  have hD : pencil.det.totalDegree < base :=
    ((flattenedCharPencil_det_degree_le G hGD).trans
      (Nat.mul_le_mul_right _ (hmn.trans (Nat.le_succ _)))).trans_lt hDegree
  have hW : WithinExponent (C * C + E * C) (M'.weight pencil.det) := by
    have h := M'.weight_det_le pencil (2 ^ E) hEntry
    rw [Fintype.card_fin] at h
    exact (((WithinExponent.self (m + n)).factorial.mul
      ((show WithinExponent E (2 ^ E) from le_rfl).pow (m + n))).narrow h).mono
        (Nat.add_le_add (Nat.mul_le_mul hmn hmn) (Nat.mul_le_mul_left _ hmn))
  refine ⟨fun i j => (flattenedCharPencil_degree_le G hGD i j).trans_lt ?_, hD, ?_⟩
  · exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos C)).trans_lt hDegree
  · exact radixGridSampleAbs_le base hb pencil hD _ hW

end RelativizedClasses
