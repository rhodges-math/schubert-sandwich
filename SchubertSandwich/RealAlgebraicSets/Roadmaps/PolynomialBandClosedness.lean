import SchubertSandwich.RealAlgebraicSets.Roadmaps.ClosedBandFormula
import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableSetPolynomialMinima

/-! # Closedness of polynomial bands in the order topology -/

namespace RealAlgebraicSets

open Set PolynomialSystems OrderedPolynomialFormula MvPolynomial

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m n E I : ℕ}

/-- The point set of a closed polynomial band is box-closed. -/
theorem boxClosed_polynomialClosedBand
    (p : Fin E → MvPolynomial (Fin (m + n)) ℤ) (q : Fin I → MvPolynomial (Fin (m + n)) ℤ)
    (g : MvPolynomial (Fin (m + n)) ℤ) (a b : MvPolynomial (Fin m) ℤ)
    (c : Fin m → K) :
    let S := {x : Fin n → K | (polynomialClosedBandFormula p q g a b).holds (prependVector c n x)}
    boxClosure S ⊆ S := by
  let : TopologicalSpace K := Preorder.topology K
  let : OrderTopology K := ⟨rfl⟩
  let P (i : Fin E) (x : Fin n → K) := eval x (specializeCoefficientBlock c (p i))
  let Q (j : Fin I) (x : Fin n → K) := eval x (specializeCoefficientBlock c (q j))
  let G (x : Fin n → K) := eval x (specializeCoefficientBlock c g)
  let a₀ := eval₂Hom (Int.castRingHom K) c a
  let b₀ := eval₂Hom (Int.castRingHom K) c b
  let S := {x : Fin n → K | (polynomialClosedBandFormula p q g a b).holds (prependVector c n x)}
  have hS : S = ((⋂ i, P i ⁻¹' {0}) ∩ ⋂ j, Q j ⁻¹' Ici 0) ∩ G ⁻¹' Icc a₀ b₀ := by
    ext x
    change (polynomialClosedBandFormula p q g a b).holds (prependVector c n x) ↔ _
    rw [holds_polynomialClosedBandFormula, holds_basicPolynomialFormula]
    simp only [mem_inter_iff, mem_iInter, mem_preimage, mem_singleton_iff, mem_Ici,
      P, Q, G, a₀, b₀, eval_specializeCoefficientBlock]
  have hclosed : IsClosed S := by
    rw [hS]
    exact ((isClosed_iInter fun i => isClosed_singleton.preimage (continuous_eval _)).inter
      (isClosed_iInter fun j => isClosed_Ici.preimage (continuous_eval _))).inter
      (isClosed_Icc.preimage (continuous_eval _))
  exact (boxClosure_subset_closure S).trans hclosed.closure_subset

end RealAlgebraicSets
