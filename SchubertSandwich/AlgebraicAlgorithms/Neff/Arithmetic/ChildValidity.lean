import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.ChildMatching
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.RealRootMatching
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Bounds.RecursionBudget

/-! # The root bounds are preserved by each strict degree drop -/

namespace PolynomialSystems

open Complex Polynomial
open scoped Polynomial

/-- A rounded factor that matches separated source roots remains a valid node. -/
theorem NeffRecursionBudget.child_valid {ι : Type*} (source : ι → ℂ)
    (b : NeffRecursionBudget) {p q : ℚ[X]} {radius separation : ℝ}
    (hp : b.Valid radius separation p) (hq : q.Monic) (hdeg : q.natDegree < p.natDegree)
    (hbound : ∀ i, ‖source i‖ ≤ b.nodeRadius radius p.natDegree)
    (hsep : ∀ i j, i ≠ j → b.nodeSeparation separation p.natDegree ≤ ‖source i - source j‖)
    (hsep' : 2 * b.error ≤ b.nodeSeparation separation p.natDegree)
    (f : ι ≃ Fin ((q.map (Rat.castHom ℝ)).map Complex.ofRealHom).natDegree)
    (hf : ∀ i, ‖source i - complexRootEnumeration ((q.map (Rat.castHom ℝ)).map Complex.ofRealHom)
      (f i)‖ < b.error) :
    b.Valid radius separation q := by
  let Q := (q.map (Rat.castHom ℝ)).map Complex.ofRealHom
  have hQ : Q.Monic := (hq.map (Rat.castHom ℝ)).map Complex.ofRealHom
  have htarget := matching_target_injective source (complexRootEnumeration Q) f hf
    (fun i j hij => hsep'.trans (hsep i j hij))
  have hnodup : Q.roots.Nodup := by
    rw [← complexRootEnumeration_multiset]
    exact List.nodup_ofFn.mpr htarget
  have hSep : Q.Separable := (nodup_roots_iff_of_splits hQ.ne_zero (IsAlgClosed.splits Q)).mp hnodup
  obtain ⟨hR, hS⟩ := childRootBounds source hQ.ne_zero f hf hbound hsep
  refine ⟨hdeg.le.trans hp.degree_le, hq, hSep, ?_, ?_⟩
  · intro z hz
    exact (hR z hz).le.trans (b.radius_step radius hp.degree_le hdeg)
  · intro z w hz hw hne
    exact (b.separation_step separation hp.degree_le hdeg).trans (hS z w hz hw hne).le

end PolynomialSystems
