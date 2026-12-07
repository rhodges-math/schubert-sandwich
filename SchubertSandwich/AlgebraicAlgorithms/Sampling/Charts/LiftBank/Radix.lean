import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.LiftBank.Polynomial
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Polynomials.LiftedCoefficientBanks

/-! # The radix meaning of the finite lifted sign constraints -/

namespace PolynomialSystems

open Polynomial MvPolynomial

private noncomputable def liftRadixMap (radix k : ℕ) :
    Polynomial (MvPolynomial (Fin k) ℤ) →+* Polynomial ℤ :=
  Polynomial.eval₂RingHom ((Polynomial.expand ℤ radix).toRingHom.comp (radixPolynomial radix))
    Polynomial.X

private theorem liftRadixMap_C (radix : ℕ) {k : ℕ} (p : MvPolynomial (Fin k) ℤ) :
    liftRadixMap radix k (Polynomial.C p) = expand ℤ radix (radixPolynomial radix p) := by
  exact Polynomial.eval₂_C _ _

private theorem liftRadixMap_X (radix k : ℕ) :
    liftRadixMap radix k Polynomial.X = Polynomial.X := by
  exact Polynomial.eval₂_X _ _

private theorem radixPolynomial_C_apply (radix k : ℕ) (a : ℤ) :
    radixPolynomial (n := k) radix (MvPolynomial.C a) = Polynomial.C a := by
  rw [radixPolynomial, MvPolynomial.eval₂Hom_C]

private theorem radixPolynomial_X_apply (radix : ℕ) {k : ℕ} (i : Fin k) :
    radixPolynomial radix (MvPolynomial.X i) = Polynomial.X ^ (radix ^ i.val) := by
  rw [radixPolynomial, MvPolynomial.eval₂Hom_X']

/-- Extract the low variable, then expand all the other exponents by one radix digit. -/
theorem radixPolynomial_finSuccEquiv (radix : ℕ) {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℤ) :
    radixPolynomial radix p = liftRadixMap radix k (MvPolynomial.finSuccEquiv ℤ k p) := by
  let F := (liftRadixMap radix k).comp (MvPolynomial.finSuccEquiv ℤ k).toRingHom
  change radixPolynomial radix p = F p
  suffices h : F = radixPolynomial radix by rw [h]
  apply MvPolynomial.ringHom_ext
  · intro z
    change liftRadixMap radix k (MvPolynomial.finSuccEquiv ℤ k (MvPolynomial.C z)) =
      radixPolynomial radix (MvPolynomial.C z)
    rw [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]
    change liftRadixMap radix k (Polynomial.C (MvPolynomial.C z)) =
      radixPolynomial radix (MvPolynomial.C z)
    simp only [liftRadixMap_C, radixPolynomial_C_apply, Polynomial.expand_C]
  · intro i
    change liftRadixMap radix k (MvPolynomial.finSuccEquiv ℤ k (MvPolynomial.X i)) =
      radixPolynomial radix (MvPolynomial.X i)
    cases i using Fin.cases with
    | zero =>
      rw [MvPolynomial.finSuccEquiv_X_zero, liftRadixMap_X, radixPolynomial_X_apply,
        Fin.val_zero, pow_zero, pow_one]
    | succ i =>
      rw [MvPolynomial.finSuccEquiv_X_succ, liftRadixMap_C, radixPolynomial_X_apply,
        radixPolynomial_X_apply, map_pow, Polynomial.expand_X, ← pow_mul, Fin.val_succ,
        Nat.pow_succ, Nat.mul_comm radix]

/-- The physical unsigned expansion and signed rows encode the lifted polynomials. -/
theorem samplingLiftPolynomial_radix {m k : ℕ} (radix : ℕ)
    (g : Fin m → MvPolynomial (Fin k) ℤ) (test : LiftedSignTest (Fin m)) :
    samplingLiftPolynomial radix (fun i => radixPolynomial radix (g i)) (some test) =
      radixPolynomial radix (finiteLiftedSignTest g test) := by
  rw [radixPolynomial_finSuccEquiv, finiteLiftedSignTest_univariate]
  rcases test with ⟨_ | ⟨j, i⟩, sg⟩
  · cases sg <;> simp [samplingLiftPolynomial, samplingLiftUnsigned, liftRadixMap_X]
  · have he₀ : (j = 0) ↔ j.val = 0 := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    have he₁ : (j = 1) ↔ j.val = 1 := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    cases sg <;> by_cases h₀ : j.val = 0 <;> by_cases h₁ : j.val = 1 <;>
      simp [samplingLiftPolynomial, samplingLiftUnsigned, h₀, h₁, he₀, he₁,
        liftRadixMap_C, liftRadixMap_X] <;> exact mul_comm _ _

end PolynomialSystems
