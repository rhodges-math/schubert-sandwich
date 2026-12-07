import SchubertSandwich.PolynomialSystems.Elimination.StationarityGram
import SchubertSandwich.PolynomialSystems.Elimination.JacobianHomogeneous
import Mathlib.Algebra.MvPolynomial.CommRing

/-! # Polynomial equations encoding first-order stationarity -/

namespace PolynomialSystems

open MvPolynomial Matrix
open scoped Classical

variable {σ ι : Type*}

/-- The determinant degree is bounded by the matrix dimension times the entry degree. -/
theorem totalDegree_det_le {τ R : Type*} [CommRing R] [Fintype τ] [DecidableEq τ]
    (M : Matrix τ τ (MvPolynomial σ R)) (d : ℕ) (hM : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ Fintype.card τ * d := by
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro π _
  have hs : (C ((π.sign : ℤ) : R) : MvPolynomial σ R) = ((π.sign : ℤ) : MvPolynomial σ R) :=
    map_intCast _ _
  change (((π.sign : ℤ) • (∏ i, M (π i) i)) : MvPolynomial σ R).totalDegree ≤ _
  rw [zsmul_eq_mul, ← hs]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  have hSum : (∑ j, (M (π j) j).totalDegree) ≤ ∑ _j : τ, d :=
    Finset.sum_le_sum fun j _ => hM _ j
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] using hSum

variable [Fintype σ]

private noncomputable def gradientPolynomialMatrix {K : Type*} [CommRing K] (f : MvPolynomial σ K)
    (g : ι → MvPolynomial σ K) (D : Finset ι) :
    Matrix (Option {i // i ∈ D}) σ (MvPolynomial σ K) :=
  Matrix.of fun row j => pderiv j (row.elim f (fun i => g i.val))

/-- The rows contain the gradients of the objective and active constraints. -/
noncomputable abbrev stationarityGradientMatrix {K : Type*} [CommRing K] (f : MvPolynomial σ K)
    (g : ι → MvPolynomial σ K) (D : Finset ι) := gradientPolynomialMatrix f g D

/-- The stationarity polynomial includes the Gram determinant and the squares of
the constraints required to be active. -/
noncomputable def stationarityPolynomial {K : Type*} [CommRing K]
    (f : MvPolynomial σ K) (g : ι → MvPolynomial σ K) (D : Finset ι) : MvPolynomial σ K :=
  let P := gradientPolynomialMatrix f g D
  (P * P.transpose).det + ∑ i ∈ D, (g i) ^ 2

/-- Specializing the coefficients commutes with the stationarity equations. -/
theorem map_stationarityPolynomial {K L : Type*} [CommRing K] [CommRing L]
    (φ : K →+* L) (f : MvPolynomial σ K) (g : ι → MvPolynomial σ K) (D : Finset ι) :
    map φ (stationarityPolynomial f g D) =
      stationarityPolynomial (map φ f) (fun i => map φ (g i)) D := by
  let P := gradientPolynomialMatrix f g D
  let Q := gradientPolynomialMatrix (map φ f) (fun i => map φ (g i)) D
  let Φ : MvPolynomial σ K →+* MvPolynomial σ L := map φ
  have hP : P.map Φ = Q := by
    apply Matrix.ext
    intro row j
    cases row <;> simp only [P, Q, Φ, gradientPolynomialMatrix, Matrix.map_apply,
      Matrix.of_apply, Option.elim, pderiv_map]
  have hPt : P.transpose.map Φ = Q.transpose := by
    rw [Matrix.transpose_map, hP]
  change Φ ((P * P.transpose).det + ∑ i ∈ D, (g i) ^ 2) =
    (Q * Q.transpose).det + ∑ i ∈ D, (map φ (g i)) ^ 2
  rw [map_add, RingHom.map_det Φ, RingHom.mapMatrix_apply, Matrix.map_mul, hP, hPt, map_sum]
  simp only [map_pow, Φ]

/-- Evaluation of the stationarity polynomial evaluates the Gram matrix and each
active constraint. -/
theorem aeval_stationarityPolynomial (f : MvPolynomial σ ℝ) (g : ι → MvPolynomial σ ℝ)
    (D : Finset ι) (x : σ → ℝ) :
    let M := activeGradientMatrix f g D x
    aeval x (stationarityPolynomial f g D) = (M * M.transpose).det + ∑ i ∈ D, (aeval x (g i)) ^ 2
      := by
  let P := gradientPolynomialMatrix f g D
  let φ : MvPolynomial σ ℝ →+* ℝ := (aeval x).toRingHom
  let M := activeGradientMatrix f g D x
  have hM : P.map φ = M := by ext i j; rfl
  have hMt : P.transpose.map φ = M.transpose := by ext i j; rfl
  change φ ((P * P.transpose).det + ∑ i ∈ D, (g i) ^ 2) = _
  rw [map_add, RingHom.map_det φ, RingHom.mapMatrix_apply, Matrix.map_mul, hM, hMt, map_sum]
  simp only [map_pow]
  rfl

/-- The exact active set of a local constrained minimum gives a zero of its
stationarity polynomial. -/
theorem stationarityPoly_zero_of_localMin (f : MvPolynomial σ ℝ) (g : ι → MvPolynomial σ ℝ)
    (S : Finset ι) (x : σ → ℝ) (hx : x ∈ polynomialFeasibleSet g S)
    (hmin : IsLocalMinOn (fun z => aeval z f) (polynomialFeasibleSet g S) x) :
    let D := S.filter (fun i => aeval x (g i) = 0)
    aeval x (stationarityPolynomial f g D) = 0 := by
  let D := S.filter (fun i => aeval x (g i) = 0)
  let M := activeGradientMatrix f g D x
  have hdet : (M * M.transpose).det = 0 := activeGradient_gram_det_eq_zero f g S x hx hmin
  change aeval x (stationarityPolynomial f g D) = 0
  rw [aeval_stationarityPolynomial, show activeGradientMatrix f g D x = M from rfl, hdet, zero_add]
  apply Finset.sum_eq_zero
  intro i hi
  rw [(Finset.mem_filter.mp hi).2, zero_pow (by decide)]

/-- This stationarity polynomial has the degree bound `2 d (1 + |D|)`. -/
theorem stationarityPolynomial_totalDegree_le {K : Type*} [CommRing K]
    (f : MvPolynomial σ K) (g : ι → MvPolynomial σ K)
    (D : Finset ι) (d : ℕ) (hf : f.totalDegree ≤ d) (hg : ∀ i ∈ D, (g i).totalDegree ≤ d) :
    (stationarityPolynomial f g D).totalDegree ≤ 2 * d * (1 + D.card) := by
  let P := gradientPolynomialMatrix f g D
  have hP (row : Option {i // i ∈ D}) (j : σ) : (P row j).totalDegree ≤ d - 1 := by
    change (pderiv j (row.elim f (fun i => g i.val))).totalDegree ≤ _
    apply (pderiv_totalDegree_lt _ _).trans
    apply Nat.sub_le_sub_right
    cases row with
    | none => exact hf
    | some i => exact hg i.val i.property
  have hGram (i j : Option {i // i ∈ D}) : ((P * P.transpose) i j).totalDegree ≤
      2 * (d - 1) := by
    rw [Matrix.mul_apply]
    apply totalDegree_finsetSum_le
    intro k _
    exact (totalDegree_mul _ _).trans (by
      rw [Nat.two_mul]
      exact Nat.add_le_add (hP i k) (hP j k))
  change ((P * P.transpose).det + ∑ i ∈ D, (g i) ^ 2).totalDegree ≤ _
  apply (totalDegree_add _ _).trans
  refine max_le ?_ ?_
  · apply (totalDegree_det_le _ _ hGram).trans
    rw [Fintype.card_option, Fintype.card_coe, Nat.add_comm D.card, Nat.mul_comm (1 + D.card)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.sub_le d 1))
  · have hSq : (∑ i ∈ D, (g i) ^ 2).totalDegree ≤ 2 * d := by
      apply totalDegree_finsetSum_le
      intro i hi
      rw [pow_two, Nat.two_mul]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add (hg i hi) (hg i hi))
    exact hSq.trans (Nat.le_mul_of_pos_right _ (by omega))

end PolynomialSystems
