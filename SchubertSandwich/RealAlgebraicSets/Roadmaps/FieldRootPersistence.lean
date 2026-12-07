import SchubertSandwich.RealAlgebraicSets.Roadmaps.ImplicitPolynomialFormula
import SchubertSandwich.RealAlgebraicSets.Roadmaps.SymbolicCoefficientBlocks

/-! # Persistence for polynomial systems over real closed extensions -/

namespace PolynomialSystems

open MvPolynomial Matrix RealAlgebraicSets

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] {p n : ℕ}

omit [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] in
private theorem eval_state_block_rename {m : ℕ}
    (a : Fin m → K) (c : Fin p → K) (x : Fin n → K)
    (q : MvPolynomial (Fin (m + (p + n))) ℤ) :
    eval₂Hom (Int.castRingHom K) (prependVector (prependVector a p c) n x)
      (rename (Fin.cast (Nat.add_assoc m p n).symm) q) =
        eval (prependVector c n x) (specializeCoefficientBlock a q) := by
  rw [eval₂Hom_rename, eval_specializeCoefficientBlock, ← prependVector_associative a c x]
  congr 1

omit [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] in
private theorem eval_pderiv_state_block_rename {m : ℕ}
    (a : Fin m → K) (c : Fin p → K) (x : Fin n → K) (j : Fin n)
    (q : MvPolynomial (Fin (m + (p + n))) ℤ) :
    eval₂Hom (Int.castRingHom K) (prependVector (prependVector a p c) n x)
      (pderiv (prependedIndex (m + p) n j) (rename (Fin.cast (Nat.add_assoc m p n).symm) q)) =
        eval (prependVector c n x) (pderiv (prependedIndex p n j) (specializeCoefficientBlock a q))
          := by
  classical
  let l : Fin (m + (p + n)) → Fin ((m + p) + n) := Fin.cast (Nat.add_assoc m p n).symm
  let j' := prependedIndex m (p + n) (prependedIndex p n j)
  have hj : l j' = prependedIndex (m + p) n j := by
    apply Fin.ext
    simp [l, j']
  rw [← hj, pderiv_rename (Fin.cast_injective _), eval_state_block_rename,
    ← specializeCoefficientBlock_pderiv]

omit [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] in
private theorem evaluate_renamed_state_jacobian {m : ℕ}
    (a : Fin m → K) (c : Fin p → K) (x : Fin n → K)
    (Q : Fin n → MvPolynomial (Fin (m + (p + n))) ℤ) :
    eval₂Hom (Int.castRingHom K) (prependVector (prependVector a p c) n x)
      (stateJacobianDetPolynomial (fun i => rename (Fin.cast (Nat.add_assoc m p n).symm) (Q i))) =
        (stateJacobian (fun i => specializeCoefficientBlock a (Q i))
          (prependVector c n x)).det := by
  classical
  rw [stateJacobianDetPolynomial, RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, stateJacobian]
  exact eval_pderiv_state_block_rename a c x j (Q i)

end PolynomialSystems
