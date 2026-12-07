import SchubertSandwich.RealAlgebraicSets.Milnor

/-! # Weak inequalities as quadratic equations

Writing a nonnegative polynomial as a square gives an extra variable for
each weak inequality. Forgetting the extra variables recovers the original
set, so the bound for algebraic sets applies to this projection.
-/

namespace RealAlgebraicSets

open Set MvPolynomial

variable {σ ι κ : Type*}

/-- Common equations together with weak nonnegativity conditions. -/
def weakZeroSet (p : ι → MvPolynomial σ ℝ) (q : κ → MvPolynomial σ ℝ) :
    Set (σ → ℝ) :=
  zeroSet p ∩ {x | ∀ j, 0 ≤ aeval x (q j)}

/-- One extra square variable for every weak inequality. -/
noncomputable def squareSlack (p : ι → MvPolynomial σ ℝ) (q : κ → MvPolynomial σ ℝ) :
    ι ⊕ κ → MvPolynomial (σ ⊕ κ) ℝ
  | .inl i => rename Sum.inl (p i)
  | .inr j => rename Sum.inl (q j) - X (.inr j) ^ 2

/-- Projection from the square slack representation gives exactly the original set. -/
theorem weakZeroSet_eq_image (p : ι → MvPolynomial σ ℝ) (q : κ → MvPolynomial σ ℝ) :
    weakZeroSet p q = (fun z : (σ ⊕ κ) → ℝ => z ∘ Sum.inl) '' zeroSet (squareSlack p q) := by
  ext x
  constructor
  · rintro ⟨hp, hq⟩
    let z := Sum.elim x fun j => Real.sqrt (aeval x (q j))
    refine ⟨z, ?_, rfl⟩
    intro i
    cases i with
    | inl i =>
      rw [squareSlack, aeval_rename]
      exact hp i
    | inr j =>
      simp only [squareSlack, map_sub, aeval_rename, map_pow, aeval_X, sub_eq_zero]
      exact (Real.sq_sqrt (hq j)).symm
  · rintro ⟨z, hz, rfl⟩
    constructor
    · intro i
      have h := hz (Sum.inl i)
      rwa [squareSlack, aeval_rename] at h
    · intro j
      have h := hz (Sum.inr j)
      rw [squareSlack, map_sub, aeval_rename, map_pow, aeval_X, sub_eq_zero] at h
      exact h ▸ sq_nonneg _

/-- Quadratic slack variables preserve the degree bound once it is at least two. -/
theorem squareSlack_degree_le {p : ι → MvPolynomial σ ℝ} {q : κ → MvPolynomial σ ℝ}
    {d : ℕ} (hd : 2 ≤ d) (hp : ∀ i, (p i).totalDegree ≤ d) (hq : ∀ j, (q j).totalDegree ≤ d) :
    ∀ t, (squareSlack p q t).totalDegree ≤ d
  | .inl i => (totalDegree_rename_le _ _).trans (hp i)
  | .inr j => (totalDegree_sub _ _).trans
    (max_le ((totalDegree_rename_le _ _).trans (hq j)) (by simpa using hd))

/-- The degree-power bound applies after projecting equations and weak inequalities. -/
theorem weakZeroSet_componentCount_le [Fintype σ] [Fintype ι] [Fintype κ]
    {p : ι → MvPolynomial σ ℝ} {q : κ → MvPolynomial σ ℝ} {d : ℕ}
    (hd : 2 ≤ d) (hp : ∀ i, (p i).totalDegree ≤ d) (hq : ∀ j, (q j).totalDegree ≤ d) :
    ENat.card (ConnectedComponents (weakZeroSet p q)) ≤
      (2 * max d 1) ^ (Fintype.card σ + Fintype.card κ) := by
  classical
  rw [weakZeroSet_eq_image]
  have hcont : Continuous (fun z : (σ ⊕ κ) → ℝ => z ∘ Sum.inl) :=
    continuous_pi fun i => continuous_apply (Sum.inl i)
  have hproj := image_componentCount_le (zeroSet (squareSlack p q)) hcont.continuousOn
  refine hproj.trans ?_
  simpa only [Fintype.card_sum] using
    (componentCount_le_of_degree (squareSlack p q) (squareSlack_degree_le hd hp hq))

end RealAlgebraicSets
