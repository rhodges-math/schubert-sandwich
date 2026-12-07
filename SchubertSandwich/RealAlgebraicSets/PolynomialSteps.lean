import SchubertSandwich.RealAlgebraicSets.WeakInequalities

/-! # Equations for a bounded sequence of polynomial operations

A step reads the fixed inputs and the preceding state. Introducing a
separate state vector at each time keeps the degree of the graph
equations bounded by the degree of a single update.
-/

noncomputable section

namespace RealAlgebraicSets

open MvPolynomial Set

variable {ι σ : Type*}

/-- The initial state and each update are polynomial in the coordinates they read. -/
structure PolynomialSteps (σ ι : Type*) where
  /-- A polynomial for each coordinate of the initial state. -/
  initial : ι → MvPolynomial σ ℝ
  /-- One update, with the fixed inputs on the left and old state coordinates on the right. -/
  update : ℕ → ι → MvPolynomial (σ ⊕ ι) ℝ

/-- Values at successive stages of a polynomial program. -/
def PolynomialSteps.run (P : PolynomialSteps σ ι) (x : σ → ℝ) : ℕ → ι → ℝ
  | 0, i => aeval x (P.initial i)
  | k + 1, i => aeval (Sum.elim x (P.run x k)) (P.update k i)

/-- Input and stage variables for a program of a given length. -/
abbrev StepVariables (σ ι : Type*) (T : ℕ) := σ ⊕ (Fin (T + 1) × ι)

/-- Copy the values of all stages into one complete valuation. -/
def PolynomialSteps.valuation (P : PolynomialSteps σ ι) (T : ℕ) (x : σ → ℝ) :
    StepVariables σ ι T → ℝ :=
  Sum.elim x fun p => P.run x p.1 p.2

/-- The equations record the initial state and every subsequent update. -/
def PolynomialSteps.equations (P : PolynomialSteps σ ι) (T : ℕ) (p : Fin (T + 1) × ι) :
    MvPolynomial (StepVariables σ ι T) ℝ :=
  X (.inr p) - if hk : p.1.val = 0 then rename Sum.inl (P.initial p.2) else
    rename (Sum.elim Sum.inl fun i => .inr (⟨p.1.val - 1, by omega⟩, i))
      (P.update (p.1.val - 1) p.2)

/-- Each equation has degree at most the degree bound for one update and for the initial state. -/
theorem PolynomialSteps.equations_degree_le (P : PolynomialSteps σ ι) (T : ℕ) {D : ℕ}
    (hD : 1 ≤ D) (hi : ∀ i, (P.initial i).totalDegree ≤ D)
    (hu : ∀ k i, (P.update k i).totalDegree ≤ D) (p : Fin (T + 1) × ι) :
    (P.equations T p).totalDegree ≤ D := by
  unfold PolynomialSteps.equations
  refine (totalDegree_sub _ _).trans (max_le (by simpa using hD) ?_)
  split_ifs
  · exact (totalDegree_rename_le _ _).trans (hi _)
  · exact (totalDegree_rename_le _ _).trans (hu _ _)

private theorem aeval_equations_zero_iff (P : PolynomialSteps σ ι) (T : ℕ)
    (z : StepVariables σ ι T → ℝ) (i : ι) (k : Fin (T + 1)) :
    aeval z (P.equations T (k, i)) = 0 ↔
      z (.inr (k, i)) = if hk : k.val = 0 then aeval (z ∘ Sum.inl) (P.initial i) else
        aeval (Sum.elim (z ∘ Sum.inl) (fun i => z (.inr (⟨k.val - 1, by omega⟩, i))))
          (P.update (k.val - 1) i) := by
  unfold PolynomialSteps.equations
  split_ifs with h
  · rw [map_sub, aeval_X, aeval_rename, sub_eq_zero]
  · rw [map_sub, aeval_X, aeval_rename, sub_eq_zero]
    have he : z ∘ Sum.elim Sum.inl (fun i => .inr (⟨k.val - 1, by omega⟩, i)) =
        Sum.elim (z ∘ Sum.inl) (fun i => z (.inr (⟨k.val - 1, by omega⟩, i))) := by
      funext a
      cases a <;> rfl
    rw [he]

/-- The complete trajectory satisfies every update equation. -/
theorem PolynomialSteps.valuation_mem_zeroSet (P : PolynomialSteps σ ι) (T : ℕ)
    (x : σ → ℝ) : P.valuation T x ∈ zeroSet (P.equations T) := by
  rintro ⟨k, i⟩
  apply (aeval_equations_zero_iff P T _ i k).mpr
  obtain ⟨k, hk⟩ := k
  cases k with
  | zero => rfl
  | succ k =>
    simp only [Nat.succ_ne_zero, PolynomialSteps.valuation, Sum.elim_inr,
      Nat.succ_sub_one, PolynomialSteps.run]
    rfl

/-- On any solution of the equations, all recorded states are the recorded trajectory. -/
theorem PolynomialSteps.valuation_eq_of_mem_zeroSet (P : PolynomialSteps σ ι) (T : ℕ)
    {z : StepVariables σ ι T → ℝ} (hz : z ∈ zeroSet (P.equations T)) :
    z = P.valuation T (z ∘ Sum.inl) := by
  have hr (k : ℕ) : ∀ hk : k < T + 1, ∀ i,
      z (.inr (⟨k, hk⟩, i)) = P.run (z ∘ Sum.inl) k i := by
    induction k with
    | zero =>
      intro hk i
      have h := (aeval_equations_zero_iff P T z i ⟨0, hk⟩).mp (hz (⟨0, hk⟩, i))
      exact h
    | succ k ih =>
      intro hk i
      have h := (aeval_equations_zero_iff P T z i ⟨k + 1, hk⟩).mp (hz (⟨k + 1, hk⟩, i))
      simp only [Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel] at h
      rw [h, PolynomialSteps.run]
      have he : Sum.elim (z ∘ Sum.inl) (fun i => z (.inr (⟨k, by omega⟩, i))) =
          Sum.elim (z ∘ Sum.inl) (P.run (z ∘ Sum.inl) k) := by
        funext j
        cases j with
        | inl j => rfl
        | inr j => exact ih (by omega) j
      rw [he]
  funext j
  cases j with
  | inl i => rfl
  | inr p => exact hr p.1.val p.1.isLt p.2

end RealAlgebraicSets
