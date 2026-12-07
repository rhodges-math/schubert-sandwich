import SchubertSandwich.PolynomialSystems.Elimination.CommonRootMatching
import SchubertSandwich.PolynomialSystems.Elimination.DerivativeEvaluationContinuous
import Mathlib.Topology.LocallyConstant.Basic

/-! # Local preservation of test-polynomial zeros on a continuous root branch -/

namespace PolynomialSystems

open Polynomial Filter Topology Set

variable {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]

/-- Fixed gcd degree fixes which of the continuously matched roots are
also roots of the test polynomial. -/
theorem eventually_isRoot_test_iff (p q : T → Polynomial ℂ) {d c : ℕ}
    (hp : ∀ s, (p s).Monic) (hd : ∀ s, (p s).natDegree = d) (hq : ∀ s, (q s).natDegree ≤ c)
    (hpC : ∀ j ≤ d, Continuous (fun s => (p s).coeff j))
    (hqC : ∀ j, Continuous (fun s => (q s).coeff j))
    (ρ : T → ℂ) (hρ : Continuous ρ) (hRoot : ∀ s, (p s).IsRoot (ρ s)) (t : T)
    (hCard : ∀ᶠ s in 𝓝 t, (p s).roots.toFinset.card = (p t).roots.toFinset.card)
    (hGcd : ∀ᶠ s in 𝓝 t, (EuclideanDomain.gcd (p s) (q s)).natDegree =
      (EuclideanDomain.gcd (p t) (q t)).natDegree) :
    ∀ᶠ s in 𝓝 t, (q s).IsRoot (ρ s) ↔ (q t).IsRoot (ρ t) := by
  classical
  let S := (p t).roots.toFinset
  have hR (a : S) : ∃ r : ℝ, 0 < r ∧ ∀ᶠ s in 𝓝 t, ∀ b : ℂ, dist b a.val < r →
      q t ≠ 0 → ((derivative^[(q t).rootMultiplicity a.val]) (q s)).eval b ≠ 0 := by
    by_cases he : q t = 0
    · exact ⟨1, zero_lt_one, Eventually.of_forall (fun _ _ _ hn => (hn he).elim)⟩
    · obtain ⟨r, hr, hTest⟩ := eventually_derivativeEval_ne_zero q hq hqC
        (derivative_eval_multiplicity_ne_zero he a.val)
      exact ⟨r, hr, hTest.mono (fun s hs b hDist _ => hs b hDist)⟩
  choose r hPos hTest using hR
  let radii := insert 1 (Finset.univ.image r)
  have hNE : radii.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let δ := radii.min' hNE
  have hPositive : 0 < δ := by
    have hm : δ ∈ radii := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hm with he | hm
    · rw [he]; exact zero_lt_one
    · obtain ⟨a, _, he⟩ := Finset.mem_image.mp hm
      exact he ▸ hPos a
  have hMin (a : S) : δ ≤ r a := Finset.min'_le _ _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  obtain ⟨R, hR, hRδ, hSep, _⟩ := exists_rootDisk_radius S hPositive
  have hMatch := eventually_match_roots_with_multiplicity p hp hd t
    (fun j hj => (hpC j hj).continuousAt) hCard hR hSep
  have hNear : ∀ᶠ s in 𝓝 t, dist (ρ s) (ρ t) < R :=
    Metric.continuousAt_iff'.mp hρ.continuousAt R hR
  filter_upwards [hMatch, hGcd, hNear, eventually_all.mpr hTest] with s hS hD hρs hL
  obtain ⟨e, he, hm⟩ := hS
  let a : S := ⟨ρ t, Multiset.mem_toFinset.mpr ((mem_roots (hp t).ne_zero).mpr (hRoot t))⟩
  let b : (p s).roots.toFinset :=
    ⟨ρ s, Multiset.mem_toFinset.mpr ((mem_roots (hp s).ne_zero).mpr (hRoot s))⟩
  have hMatched : b = e a := eq_matchedRoot_of_mem_disk hSep e he a b hρs
  have hg := gcd_rootMultiplicity_eq_of_matching (hp t).ne_zero (hp s).ne_zero e hD hm
    (fun z hne _ => hL z (e z).val ((he z).trans (hRδ.trans_le (hMin z))) hne) a
  rw [← hMatched] at hg
  exact isRoot_iff_of_gcd_multiplicity (hp t).ne_zero (hp s).ne_zero (hRoot t) (hRoot s) hg

/-- On a connected parameter stratum, each test either vanishes everywhere
along a continuously ordered branch or nowhere along it. -/
theorem isRoot_test_iff_of_preconnected [PreconnectedSpace T] (p q : T → Polynomial ℂ) {d c : ℕ}
    (hp : ∀ s, (p s).Monic) (hd : ∀ s, (p s).natDegree = d) (hq : ∀ s, (q s).natDegree ≤ c)
    (hpC : ∀ j ≤ d, Continuous (fun s => (p s).coeff j))
    (hqC : ∀ j, Continuous (fun s => (q s).coeff j))
    (ρ : T → ℂ) (hρ : Continuous ρ) (hRoot : ∀ s, (p s).IsRoot (ρ s))
    (hCard : ∀ s t, (p s).roots.toFinset.card = (p t).roots.toFinset.card)
    (hGcd : ∀ s t, (EuclideanDomain.gcd (p s) (q s)).natDegree =
      (EuclideanDomain.gcd (p t) (q t)).natDegree) (s t : T) :
    (q s).IsRoot (ρ s) ↔ (q t).IsRoot (ρ t) := by
  let test : T → Prop := fun t => (q t).IsRoot (ρ t)
  have hLocal : IsLocallyConstant test := (IsLocallyConstant.iff_eventually_eq _).mpr fun u => by
    have h := eventually_isRoot_test_iff p q hp hd hq hpC hqC ρ hρ hRoot u
      (Eventually.of_forall (fun v => hCard v u)) (Eventually.of_forall (fun v => hGcd v u))
    exact h.mono (fun _ he => propext he)
  exact Iff.of_eq (hLocal.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ s) (mem_univ t))

end PolynomialSystems
