import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.AugmentedGuardedTarskiFrame
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Construction.PhysicalCramer
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.SparseExpectedExponent

/-! # Cramer inputs from the augmented chart's exact Tarski frame -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-- The sparse word bank represents an empty sample when the root polynomial is zero. -/
theorem sturmSparseMomentWords_key_unconditional {R : Type*} [CommRing R] {m D t : ℕ}
    (f : R →+* ℝ) (p : Polynomial R) (tests : Fin m → Polynomial R) (q : ℕ)
    (hSize : sparseSturmQueryCount m D ≤ 2 ^ t)
    (e : Fin m → Fin 3) (h : (ternaryQuerySupport e).card ≤ sparseSturmSupport D) :
    sturmSparseMomentWords (D := D) f p tests q t (sturmSparseMomentKey hSize e h) =
      (signMoment (p.map f).roots.toFinset (fun x i => SignType.sign (((tests i).map f).eval
        x)) e : ℤ) := by
  by_cases hp : p.map f = 0
  · simp [sturmSparseMomentWords, determinantRealQuery, signMoment, hp]
  · exact sturmSparseMomentWords_key f p hp tests q hSize e h

end RelativizedClasses
