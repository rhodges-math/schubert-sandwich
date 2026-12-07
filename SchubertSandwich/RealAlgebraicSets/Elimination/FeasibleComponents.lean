import SchubertSandwich.PolynomialSystems.Elimination.StationarityGram
import SchubertSandwich.RealAlgebraicSets.Milnor

/-! # Finiteness of the connected components of a polynomial feasible set -/

namespace PolynomialSystems

open MvPolynomial RealAlgebraicSets Set

variable {σ ι : Type*} [Fintype σ]

/-- Polynomial weak inequalities are a continuous coordinate projection of equations
with real square slack variables, so Milnor's bound gives finitely many components. -/
theorem finite_feasibleComponents (g : ι → MvPolynomial σ ℝ) (S : Finset ι) :
    Finite (ConnectedComponents (polynomialFeasibleSet g S)) := by
  classical
  let I := {i // i ∈ S}
  let p : I → MvPolynomial (σ ⊕ I) ℝ :=
    fun i => rename Sum.inl (g i.val) - X (Sum.inr i) ^ 2
  let pr : ((σ ⊕ I) → ℝ) → (σ → ℝ) := fun z j => z (Sum.inl j)
  have hc : Continuous pr := continuous_pi fun j => continuous_apply (Sum.inl j)
  have himage : pr '' zeroSet p = polynomialFeasibleSet g S := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      intro i hi
      have h := hz ⟨i, hi⟩
      change aeval z (rename Sum.inl (g i) - X (Sum.inr (⟨i, hi⟩ : I)) ^ 2) = 0 at h
      rw [map_sub, map_pow, aeval_X, aeval_rename] at h
      exact (sub_eq_zero.mp h).symm ▸ sq_nonneg _
    · intro hx
      let z : (σ ⊕ I) → ℝ := fun j => j.elim x (fun i => Real.sqrt (aeval x (g i.val)))
      refine ⟨z, ?_, rfl⟩
      intro i
      change aeval z (rename Sum.inl (g i.val) - X (Sum.inr i) ^ 2) = 0
      rw [map_sub, aeval_rename, map_pow, aeval_X]
      change aeval x (g i.val) - Real.sqrt (aeval x (g i.val)) ^ 2 = 0
      rw [Real.sq_sqrt (hx i.val i.property), sub_self]
  let k := max 1 (Finset.univ.sup fun i => (p i).totalDegree)
  have hk : 0 < k := (by decide : 0 < 1).trans_le (le_max_left _ _)
  have hp (i : I) : (p i).totalDegree ≤ k := by
    have he : (p i).totalDegree ≤ Finset.univ.sup (fun j : I => (p j).totalDegree) :=
      Finset.le_sup (f := fun j : I => (p j).totalDegree) (Finset.mem_univ i)
    exact he.trans (le_max_right _ _)
  apply ENat.card_lt_top.mp
  rw [← himage]
  exact ((image_componentCount_le (zeroSet p) hc.continuousOn).trans
    (componentCount_le_milnor p hk hp)).trans_lt (ENat.natCast_lt_top _)

end PolynomialSystems
