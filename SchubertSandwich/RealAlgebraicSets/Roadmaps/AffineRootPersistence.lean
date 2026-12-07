import SchubertSandwich.RealAlgebraicSets.Roadmaps.InfinitesimalRootPersistence

/-! # Persistence along an affine polynomial deformation -/

namespace PolynomialSystems

open MvPolynomial RealAlgebraicSets

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The first variable interpolates between the two polynomials. -/
noncomputable def affinePolynomialDeformation (p q : MvPolynomial (Fin n) K) :
    MvPolynomial (Fin (1 + n)) K :=
  let e := X (originalIndex 1 n 0)
  (1 - e) * rename (prependedIndex 1 n) p + e * rename (prependedIndex 1 n) q

omit [CommRing K] in
private theorem prependVector_comp_state (v : K) (x : Fin n → K) :
    prependVector (fun _ : Fin 1 => v) n x ∘ prependedIndex 1 n = x :=
  funext fun _ => prependVector_prependedIndex _ _ _ _

private theorem pderiv_affinePolynomialDeformation (p q : MvPolynomial (Fin n) K) (j : Fin n) :
    pderiv (prependedIndex 1 n j) (affinePolynomialDeformation p q) =
      affinePolynomialDeformation (pderiv j p) (pderiv j q) := by
  classical
  have hj : originalIndex 1 n 0 ≠ prependedIndex 1 n j := by
    intro h
    have he := congrArg (prependVector (fun _ : Fin 1 => true) n (fun _ : Fin n => false)) h
    simp at he
  have hinj : Function.Injective (prependedIndex 1 n) := by
    intro i j h
    apply Fin.ext
    simpa only [prependVector_prependedIndex] using
      congrArg (prependVector (fun _ : Fin 1 => (0 : ℕ)) n Fin.val) h
  simp only [affinePolynomialDeformation, map_add, pderiv_mul, map_sub, pderiv_one,
    pderiv_X_of_ne hj,
    sub_zero, zero_mul, zero_add, pderiv_rename hinj]

end PolynomialSystems

namespace PolynomialSystems

open MvPolynomial RealAlgebraicSets

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L] [IsRealClosed L] {n : ℕ}

end PolynomialSystems
