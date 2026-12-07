import SchubertSandwich.PolynomialSystems.RootBound
import SchubertSandwich.PolynomialSystems.RootFamilies
import Mathlib.Data.Set.Card

/-! # The product-of-degrees bound for simple complex roots

Every finite family of simple roots persists at a sufficiently small nonexceptional
diagonal perturbation. The quotient bound controls its size. This also proves that the
entire set of simple roots is finite, regardless of other components of the zero set.
-/

namespace PolynomialSystems

open scoped Topology

variable {σ : Type*} [Fintype σ]

/-- Every finite set of simple roots satisfies the product-of-degrees bound. -/
theorem finset_simple_roots_card_le {f : σ → MvPolynomial σ ℂ} {D : σ → ℕ}
    (hdegree : ∀ i, (f i).totalDegree ≤ D i) (s : Finset (σ → ℂ))
    (hsimple : ∀ x ∈ s, IsSimpleRoot f x) : s.card ≤ ∏ i, D i := by
  classical
  have hpersist := eventually_injective_root_family f D s hsimple
  obtain ⟨ε, hεpersist, hεregular⟩ :=
    ((infinite_of_mem_nhds (0 : ℂ) hpersist).sdiff
      (finite_exceptionalParameters f D)).nonempty
  obtain ⟨roots, hinjective, hroots⟩ := hεpersist
  have hbound := perturbed_zeroLocus_card_le hdegree hεregular
  have := hbound.1.to_subtype
  let rootMap : s → MvPolynomial.zeroLocus ℂ (perturbationIdeal f D ε) := fun a =>
    ⟨roots a, (mem_perturbation_zeroLocus f D ε (roots a)).mpr fun i =>
      congrFun (hroots a) i⟩
  have hmap : Function.Injective rootMap := by
    intro a b hab
    exact hinjective (congrArg Subtype.val hab)
  have hcard := Nat.card_le_card_of_injective rootMap hmap
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hcard.trans hbound.2

/-- Simple roots of a bounded-degree square complex system form a finite set. -/
theorem finite_simple_roots {f : σ → MvPolynomial σ ℂ} {D : σ → ℕ}
    (hdegree : ∀ i, (f i).totalDegree ≤ D i) : {x | IsSimpleRoot f x}.Finite := by
  by_contra hinfinite
  have hinfinite' : Set.Infinite {x | IsSimpleRoot f x} := hinfinite
  obtain ⟨s, hs, hcard⟩ := hinfinite'.exists_subset_card_eq ((∏ i, D i) + 1)
  have hbound := finset_simple_roots_card_le hdegree s (fun x hx => hs hx)
  rw [hcard] at hbound
  exact Nat.not_succ_le_self _ hbound

/-- A square complex system has finitely many simple roots, with cardinality bounded by
the product of the individual degree bounds. -/
theorem simple_roots_finite_card_le {f : σ → MvPolynomial σ ℂ} {D : σ → ℕ}
    (hdegree : ∀ i, (f i).totalDegree ≤ D i) :
    {x | IsSimpleRoot f x}.Finite ∧ Nat.card {x | IsSimpleRoot f x} ≤ ∏ i, D i := by
  classical
  have hfinite := finite_simple_roots hdegree
  refine ⟨hfinite, ?_⟩
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfinite]
  exact finset_simple_roots_card_le hdegree hfinite.toFinset
    (fun x hx => hfinite.mem_toFinset.mp hx)

end PolynomialSystems
