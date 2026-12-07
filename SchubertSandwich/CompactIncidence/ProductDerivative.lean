import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Derivatives in two real coordinates

For a differentiable map on a real product, its two coordinate derivatives determine
the action of its Fréchet derivative on every direction.
-/

namespace CompactIncidence

/-- Two partial derivatives determine the full derivative on a real coordinate plane. -/
theorem fderiv_prod_apply_of_partials {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {p : ℝ × ℝ} {a b : F} (hf : DifferentiableAt ℝ f p)
    (ha : HasDerivAt (fun t => f (t, p.2)) a p.1)
    (hb : HasDerivAt (fun t => f (p.1, t)) b p.2) (v : ℝ × ℝ) :
    fderiv ℝ f p v = v.1 • a + v.2 • b := by
  have hpath₁ : HasDerivAt (fun t : ℝ => (t, p.2)) (1, 0) p.1 := by
    simpa only [id_eq] using (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hpath₂ : HasDerivAt (fun t : ℝ => (p.1, t)) (0, 1) p.2 := by
    simpa only [id_eq] using (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hfirst : fderiv ℝ f p (1, 0) = a :=
    (hf.hasFDerivAt.comp_hasDerivAt p.1 hpath₁).unique ha
  have hsecond : fderiv ℝ f p (0, 1) = b :=
    (hf.hasFDerivAt.comp_hasDerivAt p.2 hpath₂).unique hb
  have hsplit : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  calc
    fderiv ℝ f p v = fderiv ℝ f p (v.1 • (1, 0) + v.2 • (0, 1)) := congrArg _ hsplit
    _ = v.1 • a + v.2 • b := by rw [map_add, map_smul, map_smul, hfirst, hsecond]

end CompactIncidence
