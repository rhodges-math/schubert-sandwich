import SchubertSandwich.PolynomialSystems.Elimination.ContinuousRealRootOrder
import SchubertSandwich.PolynomialSystems.Elimination.RootSignContinuation

/-! # Continual sampling by a polynomial chart of constant rank data -/

namespace PolynomialSystems

open Polynomial

variable {T ι : Type*} [TopologicalSpace T] [FirstCountableTopology T] [PreconnectedSpace T] {n : ℕ}

/-- A chart coordinate is the indicated numerator divided by the denominator. -/
noncomputable def realChartPoint (U : Option (Fin n) → Polynomial ℝ) (r : ℝ) : Fin n → ℝ :=
  fun j => (U (some j)).eval r / (U none).eval r

/-- A real sample of a chart continues across the whole connected base while
preserving the signs of every chart test. -/
theorem exists_continuous_sampling_chart (p : T → Polynomial ℝ)
    (U : Option (Fin n) → T → Polynomial ℝ) (Q : ι → T → Polynomial ℝ) {d b c : ℕ}
    (hp : ∀ s, (p s).Monic) (hd : ∀ s, (p s).natDegree = d)
    (hU : ∀ j s, (U j s).natDegree ≤ b) (hQ : ∀ i s, (Q i s).natDegree ≤ c)
    (hpC : ∀ j ≤ d, Continuous (fun s => (p s).coeff j))
    (hUC : ∀ i j, Continuous (fun s => (U i s).coeff j))
    (hQC : ∀ i j, Continuous (fun s => (Q i s).coeff j))
    (hCard : ∀ s t, ((p s).map Complex.ofRealHom).roots.toFinset.card =
      ((p t).map Complex.ofRealHom).roots.toFinset.card)
    (hGcdU : ∀ s t,
      (EuclideanDomain.gcd ((p s).map Complex.ofRealHom) ((U none s).map
        Complex.ofRealHom)).natDegree =
      (EuclideanDomain.gcd ((p t).map Complex.ofRealHom) ((U none t).map
        Complex.ofRealHom)).natDegree)
    (hGcdQ : ∀ i s t,
      (EuclideanDomain.gcd ((p s).map Complex.ofRealHom) ((Q i s).map
        Complex.ofRealHom)).natDegree =
      (EuclideanDomain.gcd ((p t).map Complex.ofRealHom) ((Q i t).map Complex.ofRealHom)).natDegree)
    (t : T) (r : ℝ) (hr : (p t).IsRoot r) (hDen : (U none t).eval r ≠ 0) :
    ∃ ρ : T → ℝ, Continuous ρ ∧ ρ t = r ∧ (∀ s, (p s).IsRoot (ρ s)) ∧
      (∀ s, (U none s).eval (ρ s) ≠ 0) ∧
      Continuous (fun s => realChartPoint (fun j => U j s) (ρ s)) ∧
      ∀ i s, SignType.sign ((Q i s).eval (ρ s)) = SignType.sign ((Q i t).eval r) := by
  obtain ⟨N, root, hC, _, hR⟩ := exists_continuous_real_root_order p hp hd hpC hCard t
  obtain ⟨i, hi⟩ := (hR t r).mp hr
  let ρ := fun s => root s i
  have hρ := hC i
  have hρt : ρ t = r := hi
  have hRoot (s : T) : (p s).IsRoot (ρ s) := (hR s (ρ s)).mpr ⟨i, rfl⟩
  have hD (s : T) : (U none s).eval (ρ s) ≠ 0 := by
    intro h
    have hS := sign_on_continuous_root_eq p (U none) hp hd (hU none) hpC (hUC none) ρ hρ hRoot
      hCard hGcdU s t
    rw [h, hρt, sign_zero, eq_comm, sign_eq_zero_iff] at hS
    exact hDen hS
  have hEval (j : Option (Fin n)) : Continuous (fun s => (U j s).eval (ρ s)) :=
    (continuous_iterateDerivativeEval (U j) (hU j) (hUC j) 0).comp (continuous_id.prodMk hρ)
  refine ⟨ρ, hρ, hρt, hRoot, hD, continuous_pi (fun j => (hEval (some j)).div (hEval none) hD), ?_⟩
  intro j s
  rw [← hρt]
  exact sign_on_continuous_root_eq p (Q j) hp hd (hQ j) hpC (hQC j) ρ hρ hRoot hCard (hGcdQ j) s t

end PolynomialSystems
