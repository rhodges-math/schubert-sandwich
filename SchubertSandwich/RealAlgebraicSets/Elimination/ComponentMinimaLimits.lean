import SchubertSandwich.PolynomialSystems.Elimination.OpenFiniteComponents
import SchubertSandwich.RealAlgebraicSets.Elimination.NestedComponentLimits
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Constrained local minima in nested approximations of a component -/

namespace PolynomialSystems

open Set Filter Topology

variable {X : Type*} [MetricSpace X]

private theorem isCompact_componentIn {S : Set X} (hS : IsCompact S) {x : X} (hx : x ∈ S) :
    IsCompact (connectedComponentIn S x) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  rw [connectedComponentIn_eq_image hx]
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

/-- If the approximating feasible sets are closed and decrease to the initial set,
local minima in the selected truncated components have a convergent subsequence
whose limit belongs to the initial component. -/
theorem exists_component_limit_of_localMinima (F : ℕ → Set X) (Z : Set X)
    (hclosed : ∀ n, IsClosed (F n)) (hmono : Antitone F) (hlimit : (⋂ n, F n) ⊆ Z)
    (f : X → ℝ) (hf : Continuous f) (a : ℝ) (hK : IsCompact {z | f z ≤ a})
    (hfinite : ∀ n, Finite (ConnectedComponents ((F n ∩ {z | f z ≤ a}) : Set X))) {x : X}
    (hx : ∀ n, x ∈ F n) (hxa : f x < a) :
    ∃ y ∈ connectedComponentIn Z x, ∃ (u : ℕ → X) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto u atTop (𝓝 y) ∧ ∀ n, u n ∈ F (φ n) ∧ IsLocalMinOn f (F (φ n)) (u n) := by
  let K := {z | f z ≤ a}
  let T := fun n => F n ∩ K
  let C := fun n => connectedComponentIn (T n) x
  have hxT (n : ℕ) : x ∈ T n := ⟨hx n, hxa.le⟩
  have hxt (n : ℕ) : x ∈ C n := mem_connectedComponentIn (hxT n)
  have hcap (n : ℕ) : IsCompact (C n) :=
    isCompact_componentIn (hK.inter_left (hclosed n)) (hxT n)
  have hnest : Antitone C := by
    intro n m hnm
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (hxt m)
      ((connectedComponentIn_subset (T m) x).trans (inter_subset_inter_left _ (hmono hnm)))
  have hminima (n : ℕ) : ∃ y ∈ C n, IsLocalMinOn f (F n) y := by
    obtain ⟨y, hy, hmin⟩ := (hcap n).exists_isMinOn ⟨x, hxt n⟩ hf.continuousOn
    have hyT : y ∈ T n := connectedComponentIn_subset _ _ hy
    have hyc : f y < a := (hmin (hxt n)).trans_lt hxa
    have hKmem : K ∈ 𝓝 y := by
      apply Filter.mem_of_superset ((isOpen_lt hf continuous_const).mem_nhds hyc)
      intro z hz
      exact show f z ≤ a from (show f z < a from hz).le
    let : Finite (ConnectedComponents (T n)) := hfinite n
    have hc : C n ∈ 𝓝[T n] y := by
      change connectedComponentIn (T n) x ∈ 𝓝[T n] y
      rw [connectedComponentIn_eq hy]
      exact component_mem_nhdsWithin_of_finite hyT
    have hEq : 𝓝[T n] y = 𝓝[F n] y := by
      rw [show T n = K ∩ F n from inter_comm _ _]
      exact nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hKmem)
    refine ⟨y, hy, ?_⟩
    change ∀ᶠ z in 𝓝[F n] y, f y ≤ f z
    rw [← hEq]
    exact Filter.mem_of_superset hc (fun _ hz => hmin hz)
  choose u hu hmin using hminima
  have huK (n : ℕ) : u n ∈ K := (connectedComponentIn_subset _ _ (hu n)).2
  obtain ⟨y, _, φ, hφ, hy⟩ := hK.tendsto_subseq huK
  have hyC (n : ℕ) : y ∈ C n := (hcap n).isClosed.mem_of_tendsto hy (by
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop n)] with j hj
    exact hnest hj (hu (φ j)))
  have hyZ := mem_component_of_nested_stages C hnest hcap
    (fun _ => isPreconnected_connectedComponentIn) (fun z hz => hlimit (mem_iInter.mpr (fun n =>
      (connectedComponentIn_subset _ _ (mem_iInter.mp hz n)).1))) hxt hyC
  exact ⟨y, hyZ, u ∘ φ, φ, hφ, hy, fun n =>
    ⟨(connectedComponentIn_subset _ _ (hu (φ n))).1, hmin (φ n)⟩⟩

end PolynomialSystems
