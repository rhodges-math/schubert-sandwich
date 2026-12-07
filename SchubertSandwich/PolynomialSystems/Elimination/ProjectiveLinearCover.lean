import SchubertSandwich.PolynomialSystems.Elimination.ProjectiveLinear

/-! # A projective hyperplane contained in a finite union of projective hyperplanes -/

namespace PolynomialSystems

open MvPolynomial

variable {σ ι K : Type*} [Fintype σ] [Fintype ι] [Field K] [Infinite K]

/-- If every point orthogonal to `v` is orthogonal to one of finitely many nonzero
vectors, one of those vectors spans the same line as `v`. -/
theorem exists_proportional_of_linear_cover (v : σ → K) (w : ι → σ → K)
    (hv : v ≠ 0) (hw : ∀ i, w i ≠ 0)
    (hcover : ∀ u : σ → K, aeval u (projectiveLinear v) = 0 →
      ∃ i, aeval u (projectiveLinear (w i)) = 0) :
    ∃ i, ∃ c : K, c ≠ 0 ∧ w i = fun j => c * v j := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, v p ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  let c : ι → K := fun i => w i p / v p
  let r : ι → σ → K := fun i j => w i j - c i * v j
  suffices h : ∃ i, r i = 0 by
    obtain ⟨i, hi⟩ := h
    have he (j : σ) : w i j = c i * v j := sub_eq_zero.mp (congrFun hi j)
    refine ⟨i, c i, ?_, funext he⟩
    intro hc
    exact hw i (funext fun j => by rw [he, hc, zero_mul]; rfl)
  by_contra! hr
  let R := ∏ i, projectiveLinear (r i)
  have hR : R.IsHomogeneous (Fintype.card ι) := by
    have h := IsHomogeneous.prod Finset.univ (fun i => projectiveLinear (r i)) (fun _ => 1)
      (fun i _ => projectiveLinear_isHomogeneous (r i))
    simpa only [R, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_id] using h
  have hR0 : R ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => projectiveLinear_ne_zero (hr i)
  obtain ⟨u, hu⟩ : ∃ u : σ → K, aeval u R ≠ 0 := by
    by_contra! he
    exact hR0 (hR.eq_zero_of_forall_eval_eq_zero he)
  let a := (∑ j, v j * u j) / v p
  let t : σ → K := fun j => u j - if j = p then a else 0
  have heval (b : σ → K) : aeval t (projectiveLinear b) =
      (∑ j, b j * u j) - b p * a := by
    rw [aeval_projectiveLinear]
    simp only [t, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
    simp
  have hvt : aeval t (projectiveLinear v) = 0 := by
    rw [heval, show v p * a = (∑ j, v j * u j) by
      dsimp only [a]; rw [mul_comm, div_mul_cancel₀ _ hp], sub_self]
  obtain ⟨i, hi⟩ := hcover t hvt
  have hri : aeval u (projectiveLinear (r i)) = aeval t (projectiveLinear (w i)) := by
    rw [aeval_projectiveLinear, heval]
    simp only [r, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    congr 1
    change (w i p / v p) * (∑ j, v j * u j) = w i p * ((∑ j, v j * u j) / v p)
    rw [div_mul_eq_mul_div, mul_div_assoc]
  apply hu
  rw [show R = ∏ i, projectiveLinear (r i) from rfl, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hri.trans hi)

end PolynomialSystems
