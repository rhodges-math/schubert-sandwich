import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.RecursionStep

/-! # The rational real-root list at the specified split depth -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

/-- Evaluate the splitting tree and output its linear real leaves. -/
noncomputable def NeffRecursionBudget.realRootList (b : NeffRecursionBudget) (p : ℚ[X]) : List ℚ :=
  neffSplitLeaves b.split (24 * (b.initialDegree.log2 + 1)) p

/-- The deterministic leaf list is a single consistent approximation of the
real roots, with the sum of the errors along a split path. -/
theorem NeffRecursionBudget.realRootList_accuracy {b : NeffRecursionBudget} {radius separation : ℝ}
    (hguard : b.Guard radius separation) {p : ℚ[X]} (hp : b.Valid radius separation p) :
    Multiset.Rel (fun x y : ℝ => |x - y| ≤ ((24 * (b.initialDegree.log2 + 1) : ℕ) : ℝ) * b.error)
      (p.map (Rat.castHom ℝ)).roots ((b.realRootList p).map (Rat.castHom ℝ) : Multiset ℝ) := by
  let depth := 24 * (b.initialDegree.log2 + 1)
  have he : 0 ≤ b.error := by unfold NeffRecursionBudget.error; positivity
  have hdepth : (23 / 24 : ℝ) ^ depth * p.natDegree < 2 := by
    have h := mul_le_mul_of_nonneg_left (show (p.natDegree : ℝ) ≤ b.initialDegree by
      exact_mod_cast hp.degree_le) (by positivity : 0 ≤ (23 / 24 : ℝ) ^ depth)
    exact h.trans_lt (neffRecursionDepth_budget b.initialDegree)
  exact neffSplitLeaves_accuracy (Rat.castHom ℝ) b.split (b.Valid radius separation) he
    (fun _ h => h.monic) (fun _ h hdeg => b.split_step hguard h hdeg) depth p hp hdepth

end PolynomialSystems
