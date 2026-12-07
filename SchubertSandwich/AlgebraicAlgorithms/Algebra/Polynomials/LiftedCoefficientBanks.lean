import SchubertSandwich.PolynomialSystems.Elimination.FiniteLiftedSigns
import Mathlib.Algebra.MvPolynomial.Equiv

/-! # Coefficient banks for the lifted weak-sign constraints -/

namespace PolynomialSystems

open MvPolynomial Polynomial

variable {K : Type*} [CommRing K] {n : ℕ} {ι : Type*}

/-- Polynomials in the old coordinates become constants in the extra coordinate. -/
theorem finSuccEquiv_rename_succ (p : MvPolynomial (Fin n) K) :
    finSuccEquiv K n (rename Fin.succ p) = Polynomial.C p := by
  let F := (finSuccEquiv K n).toRingHom.comp (rename Fin.succ).toRingHom
  change F p = _
  have h : F = Polynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change finSuccEquiv K n (rename Fin.succ (MvPolynomial.C c)) =
        Polynomial.C (MvPolynomial.C c)
      simp only [rename_C, finSuccEquiv_apply, eval₂Hom_C, RingHom.comp_apply]
    · intro j
      change finSuccEquiv K n (rename Fin.succ (MvPolynomial.X j)) =
        Polynomial.C (MvPolynomial.X j)
      rw [rename_X, finSuccEquiv_X_succ]
  rw [h]

/-- The two nonconstant low-coordinate terms use one extra-variable power.
The sign bit negates their complete coefficient bank. -/
theorem finiteLiftedSignTest_univariate (g : ι → MvPolynomial (Fin n) K)
    (test : LiftedSignTest ι) :
    finSuccEquiv K n (finiteLiftedSignTest g test) =
      let p :=
        match test.1 with
        | none => Polynomial.X - 1
        | some (j, i) =>
          let g₀ := Polynomial.C (g i)
          if j = 0 then g₀
          else if j = 1 then Polynomial.X * g₀ - 1
          else Polynomial.X * g₀ + 1
      if test.2 then -p else p := by
  have h : (liftCoordinateEquiv n : Option (Fin n) → Fin (n + 1)) ∘ some = Fin.succ := rfl
  rcases test with ⟨_ | ⟨j, i⟩, sg⟩
  · cases sg <;>
      simp [finiteLiftedSignTest, liftedSignTest, rename_X, finSuccEquiv_X_zero,
        liftCoordinateEquiv]
  · by_cases h₀ : j = 0
    · cases sg <;>
        simp [finiteLiftedSignTest, liftedSignTest, h₀, rename_rename, h, finSuccEquiv_rename_succ]
    · have hRename : finSuccEquiv K n
          (rename ((fun (o : Option (Fin n)) => o.elim 0 Fin.succ) ∘ some) (g i)) =
            Polynomial.C (g i) := finSuccEquiv_rename_succ (g i)
      by_cases h₁ : j = 1
      · cases sg <;>
          simp [finiteLiftedSignTest, liftedSignTest, h₁, rename_rename, rename_X,
            liftCoordinateEquiv, finSuccEquiv_X_zero] <;> rw [hRename, mul_comm]
      · cases sg <;>
          simp [finiteLiftedSignTest, liftedSignTest, h₀, h₁, rename_rename, rename_X,
            liftCoordinateEquiv, finSuccEquiv_X_zero] <;> rw [hRename, mul_comm]

end PolynomialSystems
