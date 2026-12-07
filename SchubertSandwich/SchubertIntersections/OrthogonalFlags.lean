import SchubertSandwich.SchubertIntersections.AdaptedFlags
import SchubertSandwich.SchubertIntersections.ForMathlib.GramSchmidt

/-!
# Orthonormal bases with prescribed initial spans

Gram–Schmidt preserves every initial span of a finite ordered basis.
It therefore produces orthonormal frames for complete flags.

## Main results

* `exists_orthonormalBasis_flag` produces an orthonormal basis with the same flag
  as a given basis.
-/

noncomputable section

namespace SchubertIntersections

universe u v

/-- Gram–Schmidt produces an orthonormal basis with the same initial spans. -/
theorem exists_orthonormalBasis_flag {𝕜 : Type u} [RCLike 𝕜] {E : Type v}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {n : ℕ}
    (b : Module.Basis (Fin n) 𝕜 E) :
    ∃ o : OrthonormalBasis (Fin n) 𝕜 E, ∀ j, o.toBasis.flag j = b.flag j := by
  let : Module.Finite 𝕜 E := Module.Finite.of_basis b
  exact ⟨InnerProductSpace.gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis b) b,
    InnerProductSpace.gramSchmidtOrthonormalBasis_flag b⟩

end SchubertIntersections
