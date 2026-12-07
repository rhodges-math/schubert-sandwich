import SchubertSandwich.RealAlgebraicSets.Roadmaps.FieldRootPersistence
import SchubertSandwich.RealAlgebraicSets.Roadmaps.BoundedLevelSets

/-! # Persistence of a root under an infinitesimal parameter change -/

namespace PolynomialSystems

open Set MvPolynomial RealAlgebraicSets

variable {p n : ℕ}

private noncomputable def fixPolynomialParameters {K : Type*} [CommRing K] (c : Fin p → K) :
    MvPolynomial (Fin (p + n)) K →+* MvPolynomial (Fin n) K :=
  eval₂Hom C (prependVector (C ∘ c) n X)

private theorem eval_fixPolynomialParameters {K : Type*} [CommRing K]
    (P : MvPolynomial (Fin (p + n)) K) (c : Fin p → K) (x : Fin n → K) :
    eval x (fixPolynomialParameters c P) = eval (prependVector c n x) P := by
  change ((eval x).comp (fixPolynomialParameters c)) P = _
  rw [fixPolynomialParameters, comp_eval₂Hom]
  have hC : (eval x).comp C = RingHom.id K := by ext a; simp
  have hX : (fun i => eval x (prependVector (C ∘ c) n X i)) = prependVector c n x := by
    apply eq_of_blockCoordinates
    · intro i
      simp [Function.comp_apply]
    · intro i
      simp
  rw [hC, hX]
  rfl

end PolynomialSystems
