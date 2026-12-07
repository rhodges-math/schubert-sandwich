import SchubertSandwich.PolynomialSystems.Elimination.BlockCoordinates
import Mathlib.Logic.Equiv.Fin.Basic

/-! # The coordinate permutation used to split a final quantified block -/

namespace PolynomialSystems

/-- Move the last bound block to the fiber summand, leaving all base
coordinates in their original order. -/
def lastBlockEquiv (a k : ℕ) : Fin (a + k + 1) ≃ Fin k ⊕ Fin (a + 1) :=
  (finSumFinEquiv.symm : Fin (a + k + 1) ≃ Fin (a + k) ⊕ Fin 1).trans
    ((finSumFinEquiv.symm.sumCongr (Equiv.refl (Fin 1))).trans
      (((Equiv.sumComm (Fin a) (Fin k)).sumCongr (Equiv.refl (Fin 1))).trans
        ((Equiv.sumAssoc (Fin k) (Fin a) (Fin 1)).trans
          ((Equiv.refl (Fin k)).sumCongr finSumFinEquiv))))

/-- The equivalence provides exactly the points in the quantified semantics. -/
theorem lastBlockEquiv_apply_elim {a k : ℕ} (base : Fin (a + 1) → ℝ) (fiber : Fin k → ℝ) :
    Sum.elim fiber base ∘ lastBlockEquiv a k = insertLastRealBlock base fiber := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · have h : (Fin.castAdd 1 (Fin.castAdd k l)).val < a := l.isLt
      rw [insertLastRealBlock, dite_eq_left h]
      simp [lastBlockEquiv, Equiv.sumCongr, Equiv.sumComm]
      exact congrArg base (Fin.ext rfl)
    · have h₀ : ¬(Fin.castAdd 1 (Fin.natAdd a l)).val < a := by
        change ¬a + l.val < a
        omega
      have h₁ : (Fin.castAdd 1 (Fin.natAdd a l)).val < a + k := by
        change a + l.val < a + k
        exact Nat.add_lt_add_left l.isLt _
      rw [insertLastRealBlock, dite_eq_right h₀, dite_eq_left h₁]
      simp [lastBlockEquiv, Equiv.sumCongr, Equiv.sumComm]
  · have hEq : j = 0 := Subsingleton.elim _ _
    subst j
    have h₀ : ¬(Fin.natAdd (a + k) (0 : Fin 1)).val < a := by
      change ¬a + k + 0 < a
      omega
    have h₁ : ¬(Fin.natAdd (a + k) (0 : Fin 1)).val < a + k := by
      change ¬a + k + 0 < a + k
      omega
    rw [insertLastRealBlock, dite_eq_right h₀, dite_eq_right h₁]
    simp [lastBlockEquiv, Equiv.sumCongr, Equiv.sumComm]
    exact congrArg base (Fin.ext rfl)

end PolynomialSystems
