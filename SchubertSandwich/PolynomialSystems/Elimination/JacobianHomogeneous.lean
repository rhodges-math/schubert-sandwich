import SchubertSandwich.PolynomialSystems.Elimination.Homogenization
import SchubertSandwich.PolynomialSystems.SimpleRoots

/-! # Homogenizing the entries of a polynomial Jacobian -/

namespace PolynomialSystems

open MvPolynomial

variable {σ R : Type*} [CommRing R]

/-- A formal partial derivative lowers the positive degree bound by one. -/
theorem pderiv_totalDegree_lt (p : MvPolynomial σ R) (j : σ) :
    (pderiv j p).totalDegree ≤ p.totalDegree - 1 := by
  apply Finset.sup_le
  intro e he
  have hc : (pderiv j p).coeff e ≠ 0 := mem_support_iff.mp he
  rw [coeff_pderiv] at hc
  have h := le_totalDegree (p := p) (s := e + Finsupp.single j 1)
    (mem_support_iff.mpr (left_ne_zero_of_mul hc))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index (by rfl)] at h
  omega

variable [Fintype σ]

/-- A determinant of homogeneous columns has the sum of the column degrees. -/
theorem determinant_isHomogeneous [DecidableEq σ] {τ : Type*}
    (M : Matrix σ σ (MvPolynomial τ R)) (d : σ → ℕ)
    (hM : ∀ i j, (M i j).IsHomogeneous (d j)) :
    M.det.IsHomogeneous (∑ j, d j) := by
  classical
  rw [Matrix.det_apply]
  apply IsHomogeneous.sum
  intro π _
  have hp := IsHomogeneous.prod Finset.univ (fun j : σ => M (π j) j)
    d (fun j _ => hM _ _)
  have hc : (C ((π.sign : ℤ) : R) : MvPolynomial τ R).IsHomogeneous 0 :=
    isHomogeneous_C _ _
  have hcast : (C ((π.sign : ℤ) : R) : MvPolynomial τ R) = ((π.sign : ℤ) : MvPolynomial τ R) :=
    map_intCast _ _
  change (((π.sign : ℤ) • (∏ i, M (π i) i)) : MvPolynomial τ R).IsHomogeneous _
  rw [zsmul_eq_mul, ← hcast]
  simpa only [zero_add] using hc.mul hp

/-- Homogenize each partial derivative by degree `d - 1`, then take the determinant. -/
noncomputable def homogeneousJacobian [DecidableEq σ] (f : σ → MvPolynomial σ R) (d : ℕ) :
    MvPolynomial (Option σ) R :=
  (Matrix.of (fun i j => homogenizeAt (d - 1) (pderiv j (f i)))).det

/-- The homogenized Jacobian determinant has the expected projective degree. -/
theorem homogeneousJacobian_isHomogeneous [DecidableEq σ] (f : σ → MvPolynomial σ R) (d : ℕ) :
    (homogeneousJacobian f d).IsHomogeneous (Fintype.card σ * (d - 1)) := by
  have h := determinant_isHomogeneous
    (Matrix.of (fun (i j : σ) => homogenizeAt (d - 1) (pderiv j (f i)))) (fun _ => d - 1)
    (fun _ _ => homogenizeAt_isHomogeneous _ _)
  simpa only [homogeneousJacobian, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
    using h

/-- On the affine chart, the homogenized determinant evaluates to the Jacobian determinant. -/
theorem aeval_homogeneousJacobian_affine [DecidableEq σ] (f : σ → MvPolynomial σ R) (d : ℕ)
    (hf : ∀ i, (f i).totalDegree ≤ d) (x : σ → R) :
    aeval (projectiveLift 1 x) (homogeneousJacobian f d) =
      (Matrix.of (fun i j => aeval x (pderiv j (f i)))).det := by
  let φ : MvPolynomial (Option σ) R →+* R := (aeval (projectiveLift 1 x)).toRingHom
  change φ (homogeneousJacobian f d) = _
  rw [homogeneousJacobian, RingHom.map_det φ]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  exact aeval_homogenizeAt_affine _ ((pderiv_totalDegree_lt _ _).trans
    (Nat.sub_le_sub_right (hf i) 1)) x

/-- Coefficient specialization commutes with forming the homogenized Jacobian determinant. -/
theorem map_homogeneousJacobian [DecidableEq σ] {S : Type*} [CommRing S]
    (g : R →+* S) (f : σ → MvPolynomial σ R) (d : ℕ) :
    map g (homogeneousJacobian f d) = homogeneousJacobian (fun i => map g (f i)) d := by
  unfold homogeneousJacobian
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    map_homogenizeAt, pderiv_map]

end PolynomialSystems
