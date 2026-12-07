import SchubertSandwich.PolynomialSystems.Elimination.CommonRootContinuation
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Basic.Sign.Defs

/-! # A polynomial sign continues along a root branch of fixed common-root degree -/

namespace PolynomialSystems

open Polynomial Filter Topology Set

private theorem sign_eq_of_continuous_of_zero_iff {T : Type*} [TopologicalSpace T]
  [PreconnectedSpace T]
    (f : T → ℝ) (hf : Continuous f) (s t : T) (hZero : f s = 0 ↔ f t = 0)
    (hNoZero : f s ≠ 0 → ∀ u, f u ≠ 0) : SignType.sign (f s) = SignType.sign (f t) := by
  by_cases hz : f s = 0
  · rw [hz, hZero.mp hz]
  have hn := hNoZero hz
  rcases lt_or_gt_of_ne hz with hs | hs
  · have ht : f t < 0 := by
      by_contra! h
      obtain ⟨u, hu⟩ := intermediate_value_univ s t hf (show (0 : ℝ) ∈ Icc (f s) (f t) from
        ⟨hs.le, h⟩)
      exact hn u hu
    rw [sign_neg hs, sign_neg ht]
  · have ht : 0 < f t := by
      by_contra! h
      obtain ⟨u, hu⟩ := intermediate_value_univ t s hf (show (0 : ℝ) ∈ Icc (f t) (f s) from ⟨h,
        hs.le⟩)
      exact hn u hu
    rw [sign_pos hs, sign_pos ht]

variable {T : Type*} [TopologicalSpace T] [FirstCountableTopology T] [PreconnectedSpace T]

private theorem isRoot_map_real_iff (p : Polynomial ℝ) (y : ℝ) :
    (p.map Complex.ofRealHom).IsRoot (y : ℂ) ↔ p.IsRoot y := by
  rw [IsRoot, IsRoot, Polynomial.eval_map]
  change p.eval₂ Complex.ofRealHom (Complex.ofRealHom y) = 0 ↔ p.eval y = 0
  rw [Polynomial.eval₂_hom, map_eq_zero_iff _ Complex.ofReal_injective]

/-- On a connected stratum of fixed sampling degree, distinct-root count, and
common-root degree, every continued real root has fixed test sign. -/
theorem sign_on_continuous_root_eq (p q : T → Polynomial ℝ) {d c : ℕ}
    (hp : ∀ s, (p s).Monic) (hd : ∀ s, (p s).natDegree = d) (hq : ∀ s, (q s).natDegree ≤ c)
    (hpC : ∀ j ≤ d, Continuous (fun s => (p s).coeff j))
    (hqC : ∀ j, Continuous (fun s => (q s).coeff j))
    (ρ : T → ℝ) (hρ : Continuous ρ) (hRoot : ∀ s, (p s).IsRoot (ρ s))
    (hCard : ∀ s t, ((p s).map Complex.ofRealHom).roots.toFinset.card =
      ((p t).map Complex.ofRealHom).roots.toFinset.card)
    (hGcd : ∀ s t, (EuclideanDomain.gcd ((p s).map Complex.ofRealHom) ((q s).map
      Complex.ofRealHom)).natDegree =
      (EuclideanDomain.gcd ((p t).map Complex.ofRealHom) ((q t).map Complex.ofRealHom)).natDegree)
        (s t : T) :
    SignType.sign ((q s).eval (ρ s)) = SignType.sign ((q t).eval (ρ t)) := by
  let P := fun s => (p s).map Complex.ofRealHom
  let Q := fun s => (q s).map Complex.ofRealHom
  have hDeg (g : Polynomial ℝ) : (g.map Complex.ofRealHom).natDegree = g.natDegree :=
    natDegree_map_eq_of_injective Complex.ofReal_injective _
  have hCoe (g : T → Polynomial ℝ) (j : ℕ) (h : Continuous fun s => (g s).coeff j) :
      Continuous (fun s => ((g s).map Complex.ofRealHom).coeff j) := by
    simp only [coeff_map, Complex.ofRealHom_eq_coe]
    exact Complex.continuous_ofReal.comp h
  have hZ (u v : T) : (q u).eval (ρ u) = 0 ↔ (q v).eval (ρ v) = 0 := by
    change (q u).IsRoot (ρ u) ↔ (q v).IsRoot (ρ v)
    rw [← isRoot_map_real_iff (q u) (ρ u), ← isRoot_map_real_iff (q v) (ρ v)]
    exact isRoot_test_iff_of_preconnected P Q (fun u => (hp u).map _) (fun u => (hDeg _).trans (hd
      u))
      (fun u => (hDeg _).trans_le (hq u)) (fun j hj => hCoe p j (hpC j hj)) (fun j => hCoe q j
        (hqC j))
      (fun u => (ρ u : ℂ)) (Complex.continuous_ofReal.comp hρ)
      (fun u => (isRoot_map_real_iff _ _).mpr (hRoot u)) hCard hGcd u v
  refine sign_eq_of_continuous_of_zero_iff (fun u => (q u).eval (ρ u)) ?_ s t (hZ s t) ?_
  · have hEval := continuous_iterateDerivativeEval q hq hqC 0
    exact hEval.comp (continuous_id.prodMk hρ)
  · intro he u hu
    exact he ((hZ s u).mpr hu)

end PolynomialSystems
