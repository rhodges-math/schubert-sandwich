import SchubertSandwich.PolynomialSystems.Elimination.AffineRootCount
import SchubertSandwich.PolynomialSystems.Elimination.AffineSimpleParameters
import SchubertSandwich.PolynomialSystems.Elimination.DiagonalResultant
import SchubertSandwich.PolynomialSystems.Elimination.PolynomialSystemLine

/-! # A perturbation line with the full regular root count -/

namespace PolynomialSystems

open MvPolynomial Set

variable {n : ℕ}

private theorem leading_shifted_diagonal {d : ℕ} (hd : 0 < d) (a : ℂ) (i : Fin n) :
    homogeneousComponent d (shiftedDiagonalSystem d a i) = X i ^ d := by
  rw [shiftedDiagonalSystem, map_sub, homogeneousComponent_eq_self (isHomogeneous_X_pow i d),
    homogeneousComponent_of_mem (isHomogeneous_C _ _), ite_eq_right hd.ne', sub_zero]

private theorem shifted_diagonal_degree_le (d : ℕ) (a : ℂ) (i : Fin n) :
    (shiftedDiagonalSystem d a i).totalDegree ≤ d := by
  exact (totalDegree_sub _ _).trans (by simp [totalDegree_X_pow])

/-- Every system of degree at most `d` is reached at the endpoint of a line whose regular
specializations have exactly `d^n` simple affine roots, no roots at infinity and a nonzero
resultant. A single polynomial vanishes at every excluded parameter. -/
theorem exists_regular_resultant_pencil (f : Fin n → MvPolynomial (Fin n) ℂ) {d : ℕ}
    (hd : 0 < d) (hf : ∀ i, (f i).totalDegree ≤ d) :
    ∃ (J : Fin n → MvPolynomial (Fin n) ℂ) (q : Polynomial ℂ),
      (∀ i, (J i).totalDegree ≤ d) ∧ q.eval 0 ≠ 0 ∧
      ∀ t, q.eval t ≠ 0 →
        let fₜ := fun i => specializePolynomial t (polynomialLine (J i) (f i))
        (∀ v : Option (Fin n) → ℂ, v none = 0 →
          (∀ i, aeval v (homogenizeAt d (fₜ i)) = 0) → v = 0) ∧
        (∀ x : Fin n → ℂ, (∀ i, aeval x (fₜ i) = 0) → IsSimpleRoot fₜ x) ∧
        Nat.card {x : Fin n → ℂ | ∀ i, aeval x (fₜ i) = 0} = d ^ n ∧
        affineResultant fₜ d chartLinearCoefficients ≠ 0 := by
  obtain ⟨a, ha, hR₀⟩ := exists_shiftedDiagonal_resultant_ne_zero (n := n) d
  let J : Fin n → MvPolynomial (Fin n) ℂ := shiftedDiagonalSystem d a
  let F := fun i => polynomialLine (J i) (f i)
  have hbase (i : Fin n) : specializePolynomial 0 (F i) = J i :=
    specializePolynomial_line_zero _ _
  have hdegree (t : ℂ) (i : Fin n) : (specializePolynomial t (F i)).totalDegree ≤ d :=
    specializePolynomial_line_degree_le (shifted_diagonal_degree_le d a i) (hf i) t
  have hLeading (x : Fin n → ℂ) (hx : ∀ i,
      aeval x (homogeneousComponent d (specializePolynomial 0 (F i))) = 0) : x = 0 := by
    funext i
    have hi := hx i
    rw [hbase, show J i = shiftedDiagonalSystem d a i from rfl,
      leading_shifted_diagonal hd, map_pow, aeval_X] at hi
    by_contra! hn
    exact pow_ne_zero _ hn hi
  obtain ⟨qInfinity, hqInfinity, hgoodInfinity⟩ :=
    exists_infinity_exception_polynomial F (fun _ => d) 0 hLeading
  have hsimpleBase (x : Fin n → ℂ) (hx : ∀ i, aeval x (specializePolynomial 0 (F i)) = 0) :
      IsSimpleRoot (fun i => specializePolynomial 0 (F i)) x := by
    simp_rw [hbase] at hx ⊢
    exact shifted_diagonal_root_simple hd ha x hx
  obtain ⟨qJ, hqJ, hgoodJ⟩ := exists_singular_exception_polynomial F d hdegree 0
    (hgoodInfinity 0 (by simp [hqInfinity])) hsimpleBase
  let qR := affineResultant F d chartLinearCoefficients
  have hqR (t : ℂ) : qR.eval t =
      affineResultant (fun i => specializePolynomial t (F i)) d chartLinearCoefficients := by
    change (Polynomial.evalRingHom t) (affineResultant F d chartLinearCoefficients) = _
    rw [map_affineResultant]
    congr 1
    funext i
    cases i <;> simp [chartLinearCoefficients]
  have hqR₀ : qR.eval 0 ≠ 0 := by
    rw [hqR]
    simp_rw [hbase]
    exact hR₀
  let q := qInfinity * qJ * qR
  have hq₀ : q.eval 0 ≠ 0 := by
    simpa only [q, Polynomial.eval_mul, hqInfinity, hqJ, mul_one, one_mul] using hqR₀
  let bad := {t : ℂ | q.IsRoot t}
  have hq : q ≠ 0 := by intro h; exact hq₀ (by simp [h])
  have hbad : bad.Finite := Polynomial.finite_setOfPred_isRoot hq
  have hparts (t : ℂ) (ht : t ∉ bad) :
      qInfinity.eval t ≠ 0 ∧ qJ.eval t ≠ 0 ∧ qR.eval t ≠ 0 := by
    change q.eval t ≠ 0 at ht
    simpa only [q, Polynomial.eval_mul, mul_ne_zero_iff, and_assoc] using ht
  have hpath (t : ℂ) (ht : t ∉ bad) := card_affine_roots_eq_of_regular_compl F d hdegree hbad
    (fun t ht => hgoodInfinity _ (hparts t ht).1) (fun t ht => hgoodJ _ (hparts t ht).2.1)
    (s := 0) hq₀ ht
  refine ⟨J, q, shifted_diagonal_degree_le d a, hq₀, fun t ht => ⟨hgoodInfinity _ (hparts t ht).1,
    hgoodJ _ (hparts t ht).2.1, ?_, ?_⟩⟩
  · have he := (hpath t ht).symm
    simp_rw [hbase] at he
    exact he.trans (by simpa only [Fintype.card_fin] using
      card_shifted_diagonal_roots (σ := Fin n) hd ha)
  · exact hqR t ▸ (hparts t ht).2.2

end PolynomialSystems
