import SchubertSandwich.PolynomialSystems.Elimination.AffineResultant
import SchubertSandwich.PolynomialSystems.Elimination.JacobianHomogeneous

/-! # The degree of the symbolic resultant in the linear-form coefficients -/

namespace PolynomialSystems

open MvPolynomial

variable {K : Type*} [CommRing K] {n : ℕ}

/-- Retain the coefficients of the linear form as independent variables in the determinant. -/
noncomputable def symbolicResultant (f : Fin n → MvPolynomial (Fin n) K) (d : ℕ) :
    MvPolynomial (Option (Fin n)) K :=
  affineResultant (fun i => MvPolynomial.map C (f i)) d X

/-- Evaluating the symbolic resultant gives the determinant of the specialized matrix. -/
theorem aeval_symbolicResultant (f : Fin n → MvPolynomial (Fin n) K) (d : ℕ)
    (u : Option (Fin n) → K) : aeval u (symbolicResultant f d) = affineResultant f d u := by
  let g : MvPolynomial (Option (Fin n)) K →+* K := (aeval u).toRingHom
  change g (affineResultant _ d X) = _
  have hg : g.comp C = RingHom.id K := by ext c; exact aeval_C u c
  have hf (i : Fin n) : MvPolynomial.map g (MvPolynomial.map C (f i)) = f i := by
    rw [MvPolynomial.map_map, hg, MvPolynomial.map_id]
  have hu (i : Option (Fin n)) : g (X i) = u i := aeval_X u i
  rw [map_affineResultant]
  simp_rw [hf, hu]

/-- Base coefficients can be specialized before or after building the symbolic determinant. -/
theorem map_symbolicResultant {L : Type*} [CommRing L] (g : K →+* L)
    (f : Fin n → MvPolynomial (Fin n) K) (d : ℕ) :
    map g (symbolicResultant f d) = symbolicResultant (fun i => map g (f i)) d := by
  unfold symbolicResultant
  rw [map_affineResultant]
  congr 1
  · funext i
    have hg : (map g : MvPolynomial (Option (Fin n)) K →+* MvPolynomial (Option (Fin n)) L).comp C =
        (C : L →+* MvPolynomial (Option (Fin n)) L).comp g :=
      RingHom.ext fun c => map_C g c
    simp only [MvPolynomial.map_map, hg]
  · funext i
    exact map_X g i

/-- An equation column is constant in the linear-form coefficients, and a linear-form
column is homogeneous of degree one. -/
def resultantColumnDegree (d : ℕ) (e : TruncatedExponent (Fin n) (affineResultantDegree n d)) : ℕ :=
  if (resultantExcessCoordinates e.val d).Nonempty then 0 else 1

private theorem variable_monomial_coefficient (r e : Fin n →₀ ℕ) (a : Option (Fin n)) :
    ((monomial e (X a : MvPolynomial (Option (Fin n)) K)).coeff r).IsHomogeneous 1 := by
  rw [coeff_monomial]
  split
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_zero _ _ _

private theorem symbolicColumn_degree (f : Fin n → MvPolynomial (Fin n) K) (d : ℕ)
    (r e : TruncatedExponent (Fin n) (affineResultantDegree n d)) :
    ((affineResultantColumn (fun i => MvPolynomial.map C (f i)) d (X (R := K)) e).coeff
      r.val).IsHomogeneous (resultantColumnDegree d e) := by
  classical
  let R := MvPolynomial (Option (Fin n)) K
  by_cases h : (resultantExcessCoordinates e.val d).Nonempty
  · simp only [affineResultantColumn, resultantColumnDegree, h, dite_true, ite_true]
    let i := resultantPivot e.val d h
    let exponent := e.val - Finsupp.single i d
    have hx : (monomial exponent (1 : R)) = MvPolynomial.map C (monomial exponent (1 : K)) := by
      rw [map_monomial]
      congr 1
    change ((monomial exponent (1 : R) * MvPolynomial.map C (f i)).coeff r.val).IsHomogeneous 0
    rw [hx, ← map_mul, coeff_map]
    exact isHomogeneous_C _ _
  · simp only [affineResultantColumn, resultantColumnDegree, h, dite_false, ite_false]
    have hC (a : R) : monomial e.val (1 : R) * MvPolynomial.C a = monomial e.val a := by
      rw [mul_comm, C_mul_monomial, mul_one]
    have hX (a : R) (j : Fin n) : monomial e.val a * X j =
        monomial (e.val + Finsupp.single j 1) a := by
      change monomial e.val a * monomial (Finsupp.single j 1) 1 = _
      rw [monomial_mul_monomial, mul_one]
    simp only [resultantLinear, mul_add, Finset.mul_sum, ← mul_assoc, hC, hX]
    apply IsHomogeneous.add (variable_monomial_coefficient _ _ _)
    change ((∑ j : Fin n, monomial (e.val + Finsupp.single j 1) (X (R := K) (some j))).coeff
      r.val).IsHomogeneous 1
    rw [coeff_sum]
    exact IsHomogeneous.sum _ _ _ fun _ _ => variable_monomial_coefficient _ _ _

/-- The symbolic determinant has degree equal to the number of linear-form columns. -/
theorem symbolicResultant_isHomogeneous (f : Fin n → MvPolynomial (Fin n) K) (d : ℕ) :
    (symbolicResultant f d).IsHomogeneous (∑ e : TruncatedExponent (Fin n)
      (affineResultantDegree n d), resultantColumnDegree d e) := by
  classical
  unfold symbolicResultant affineResultant
  exact determinant_isHomogeneous _ _ (symbolicColumn_degree f d)

private noncomputable def linearColumnsEquiv (d : ℕ) :
    {e : TruncatedExponent (Fin n) (affineResultantDegree n d) //
      ¬ (resultantExcessCoordinates e.val d).Nonempty} ≃ BoundedExponent (fun _ : Fin n => d) where
  toFun e := ⟨e.val.val, fun i => by
    by_contra! hi
    exact e.property ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩⟩
  invFun e := ⟨⟨e.val, by
    have hb := boundedExponent_sum_le e
    have he : e.val.sum (fun _ a => a) ≤ n * (d - 1) := by
      simpa [exponentBoxDegree, Nat.mul_comm] using hb
    exact he.trans (Nat.le_succ _)⟩, fun h => by
      obtain ⟨i, hi⟩ := h
      exact (not_le_of_gt (e.property i)) ((Finset.mem_filter.mp hi).2)⟩
  left_inv e := Subtype.ext (Subtype.ext rfl)
  right_inv e := Subtype.ext rfl

/-- There are `d^n` linear-form columns, one per monomial in the coordinate exponent box. -/
theorem sum_resultantColumnDegree (d : ℕ) :
    (∑ e : TruncatedExponent (Fin n) (affineResultantDegree n d), resultantColumnDegree d e) =
      d ^ n := by
  classical
  let E := TruncatedExponent (Fin n) (affineResultantDegree n d)
  let P := fun e : E => ¬ (resultantExcessCoordinates e.val d).Nonempty
  calc
    (∑ e : E, resultantColumnDegree d e) = ∑ e : E, if P e then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : (resultantExcessCoordinates e.val d).Nonempty
      · simp only [P, resultantColumnDegree, ite_eq_left h, ite_eq_right (not_not_intro h)]
      · simp only [P, resultantColumnDegree, ite_eq_right h, ite_eq_left h]
    _ = Fintype.card {e : E // P e} := by
      rw [Fintype.card_subtype]
      simpa only [Nat.cast_id] using (Finset.sum_boole (R := ℕ) P (Finset.univ : Finset E))
    _ = Fintype.card (BoundedExponent (fun _ : Fin n => d)) := Fintype.card_congr
      (linearColumnsEquiv d)
    _ = d ^ n := by rw [card_boundedExponent, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The symbolic determinant has homogeneous degree `d^n` in the linear-form coefficients. -/
theorem symbolicResultant_degree (f : Fin n → MvPolynomial (Fin n) K) (d : ℕ) :
    (symbolicResultant f d).IsHomogeneous (d ^ n) :=
  sum_resultantColumnDegree (n := n) d ▸ symbolicResultant_isHomogeneous f d

end PolynomialSystems
