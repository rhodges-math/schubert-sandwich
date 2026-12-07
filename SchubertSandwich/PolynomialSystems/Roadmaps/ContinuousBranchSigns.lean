import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Basic.Sign.Basic

/-! # A connected graph keeps its selected algebraic branch -/

namespace PolynomialSystems

open Set

variable {A I : Type*} [TopologicalSpace A] [PreconnectedSpace A]

/-- On a connected domain, continuous tests with exactly one vanishing
test at every point keep the same vanishing test throughout. -/
theorem zero_test_constant_of_unique [Finite I] (f : I → A → ℝ) (hf : ∀ i, Continuous (f i))
    (hcover : ∀ x, ∃ i, f i x = 0)
    (huniq : ∀ x i j, f i x = 0 → f j x = 0 → i = j)
    (x : A) (i : I) (hx : f i x = 0) : ∀ y, f i y = 0 := by
  let C := {x | f i x = 0}
  let U := ⋂ j : {j : I // j ≠ i}, {x | f j.val x ≠ 0}
  have he : C = U := by
    ext z
    constructor
    · intro hz
      apply mem_iInter.mpr
      intro t ht
      exact t.property (huniq z _ _ ht hz)
    · intro hz
      obtain ⟨j, hj⟩ := hcover z
      by_cases he : j = i
      · change f i z = 0
        rwa [he] at hj
      · exact False.elim ((mem_iInter.mp hz ⟨j, he⟩) hj)
  have hC : IsClopen C := ⟨isClosed_singleton.preimage (hf i), he.symm ▸
    isOpen_iInter_of_finite (fun j => isOpen_compl_singleton.preimage (hf j.val))⟩
  have hall := hC.eq_univ ⟨x, hx⟩
  intro y
  change y ∈ C
  rw [hall]
  exact Set.mem_univ y

/-- A continuous real-valued function with no zero on a connected
domain has constant sign. -/
theorem sign_constant_of_continuous_nonzero (f : A → ℝ) (hf : Continuous f)
    (hzero : ∀ x, f x ≠ 0) (x y : A) :
    SignType.sign (f x) = SignType.sign (f y) := by
  have h := (isPreconnected_univ : IsPreconnected (univ : Set A)).mapsTo_Ioi_or_Iio hf.continuousOn
    (fun z _ => hzero z)
  rcases h with hp | hn
  · exact (sign_eq_one_iff.mpr (hp (mem_univ x))).trans (sign_eq_one_iff.mpr (hp (mem_univ y))).symm
  · exact (sign_eq_neg_one_iff.mpr (hn (mem_univ x))).trans
      (sign_eq_neg_one_iff.mpr (hn (mem_univ y))).symm

end PolynomialSystems
