import SchubertSandwich.PolynomialSystems.Roadmaps.DiagonalPolarSpecialization
import SchubertSandwich.PolynomialSystems.Roadmaps.SamplingPolarRelations
import SchubertSandwich.PolynomialSystems.Roadmaps.JacobianFromSpecialization

/-! # Simple roots of the sampling polar equations -/

namespace PolynomialSystems

open Finset MvPolynomial

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {k : ℕ}

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem eval₂Hom_polarPencil_at_zero (p : MvPolynomial (Fin (k + 1)) K)
    (a b M : K) (d : ℕ) (x : Fin (k + 1) → AlgebraicClosure K) :
    let g := (algebraMap K (AlgebraicClosure K)).comp (Polynomial.evalRingHom 0)
    let f := algebraMap K (AlgebraicClosure K)
    eval₂Hom g x (polarPencil p a b M d) =
      f a * (∑ i : Fin (k + 1), x i ^ d) + f b * (∑ i : Fin k, x i.succ ^ 2) - f M := by
  simp [polarPencil, polarPencilLower, add_sub_assoc]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem eval₂Hom_pderiv_polarPencil_at_zero
    (p : MvPolynomial (Fin (k + 1)) K) (a b M : K) (d : ℕ)
    (x : Fin (k + 1) → AlgebraicClosure K) (j : Fin k) :
    let g := (algebraMap K (AlgebraicClosure K)).comp (Polynomial.evalRingHom 0)
    let f := algebraMap K (AlgebraicClosure K)
    eval₂Hom g x (pderiv j.succ (polarPencil p a b M d)) =
      (f a * (d : AlgebraicClosure K)) * x j.succ ^ (d - 1) + (2 * f b) * x j.succ := by
  classical
  dsimp only
  have hhigh :
      pderiv j.succ (∑ i : Fin (k + 1), X i ^ d :
        MvPolynomial (Fin (k + 1)) (Polynomial K)) =
          C (d : Polynomial K) * X j.succ ^ (d - 1) := by
    rw [map_sum, Finset.sum_eq_single j.succ]
    · simp
    · intro i _ hij
      simp [pderiv_X_of_ne hij]
    · simp
  have hlow :
      pderiv j.succ (∑ i : Fin k, X i.succ ^ 2 :
        MvPolynomial (Fin (k + 1)) (Polynomial K)) = C (2 : Polynomial K) * X j.succ := by
    rw [map_sum, Finset.sum_eq_single j]
    · rw [show (C (2 : Polynomial K) : MvPolynomial (Fin (k + 1)) (Polynomial K)) =
        2 from map_ofNat _ _]
      simp
    · intro i _ hij
      simp [pderiv_X_of_ne (fun h => hij (Fin.succ_injective _ h))]
    · simp
  simp [polarPencil, polarPencilLower, hhigh, hlow, map_ofNat, mul_assoc, mul_left_comm]

end PolynomialSystems
