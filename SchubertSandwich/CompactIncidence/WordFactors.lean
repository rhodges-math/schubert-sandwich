import SchubertSandwich.CompactIncidence.PolarFactors
import SchubertSandwich.CompactIncidence.PolarSmoothness

/-! # Supported jets of polar words

An injective source indexing assigns distinct radius and angular coordinates to every
word occurrence. Products of the corresponding supported factors record the exact word jet.
-/

noncomputable section

namespace CompactIncidence

open RationalRotations
open scoped Matrix.Norms.Frobenius

variable {ι : Type*} {n : ℕ}

private theorem coordinateEmbedding_ne {m : ℕ} (e : (Fin m ⊕ Fin m) ↪ ι) (i : Fin m) :
    e (Sum.inl i) ≠ e (Sum.inr i) := by
  intro h
  cases e.injective h

variable [DecidableEq ι]

/-- The supported polar factors of a word, in its original increasing order. -/
def polarWordFactors (word : List (Fin (n - 1)))
    (e : (Fin word.length ⊕ Fin word.length) ↪ ι) (x : ι → ℝ) :
    List (UnitaryFactor ι n) :=
  List.ofFn fun i => polarFactor (adjacentEmbedding (word.get i))
    (e (Sum.inl i)) (e (Sum.inr i)) (coordinateEmbedding_ne e i) x

/-- Distinct word occurrences have disjoint coordinate supports. -/
theorem polarWordFactors_pairwise (word : List (Fin (n - 1)))
    (e : (Fin word.length ⊕ Fin word.length) ↪ ι) (x : ι → ℝ) :
    (polarWordFactors word e x).Pairwise (fun a b => Disjoint a.support b.support) := by
  apply List.pairwise_ofFn.mpr
  intro i j hij
  change Disjoint {e (Sum.inl i), e (Sum.inr i)} {e (Sum.inl j), e (Sum.inr j)}
  apply Finset.disjoint_left.mpr
  intro k hk hk'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk hk'
  rcases hk with rfl | rfl <;>
    simp only [e.injective.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
      Sum.inl_ne_inr, Sum.inr_ne_inl, ne_of_lt hij, or_false] at hk'

/-- A word is a single supported factor with the union of its occurrence supports. -/
def wordFactor (word : List (Fin (n - 1)))
    (e : (Fin word.length ⊕ Fin word.length) ↪ ι) (x : ι → ℝ) : UnitaryFactor ι n :=
  UnitaryFactor.product (polarWordFactors word e x) (polarWordFactors_pairwise word e x)

/-- The support of a polar word is exactly its selected radial and angular source block. -/
theorem wordFactor_support (word : List (Fin (n - 1)))
    (e : (Fin word.length ⊕ Fin word.length) ↪ ι) (x : ι → ℝ) :
    (wordFactor word e x).support = Finset.univ.map e := by
  ext i
  change i ∈ factorSupportUnion (polarWordFactors word e x) ↔ _
  rw [mem_factorSupportUnion]
  constructor
  · rintro ⟨a, ha, hi⟩
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    change i ∈ ({e (Sum.inl k), e (Sum.inr k)} : Finset ι) at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with hi | hi
    · exact Finset.mem_map.mpr ⟨Sum.inl k, Finset.mem_univ _, hi.symm⟩
    · exact Finset.mem_map.mpr ⟨Sum.inr k, Finset.mem_univ _, hi.symm⟩
  · intro hi
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hi
    cases k with
    | inl k =>
      refine ⟨_, List.mem_ofFn.mpr ⟨k, rfl⟩, ?_⟩
      change i ∈ ({e (Sum.inl k), e (Sum.inr k)} : Finset ι)
      simp [hk]
    | inr k =>
      refine ⟨_, List.mem_ofFn.mpr ⟨k, rfl⟩, ?_⟩
      change i ∈ ({e (Sum.inl k), e (Sum.inr k)} : Finset ι)
      simp [hk]

variable [Fintype ι]

/-- The supported word factor records the jet of the exact original polar disk word. -/
theorem wordFactor_jet_eq_secondJet (word : List (Fin (n - 1)))
    (e : (Fin word.length ⊕ Fin word.length) ↪ ι) (x : ι → ℝ) :
    (wordFactor word e x).jet = secondJet (fun i => Pi.single i 1)
      (fun y => polarDiskWord word (fun k => y (e (Sum.inl k)))
        (fun k => y (e (Sum.inr k)))) x := by
  let functions : List ((ι → ℝ) → Matrix (Fin n) (Fin n) ℂ) :=
    List.ofFn fun i => fun y => blockEmbed (adjacentEmbedding (word.get i))
      (polarMap (coordinatePairCLM (e (Sum.inl i)) (e (Sum.inr i)) y))
  have hfunctions : ∀ f ∈ functions, ContDiff ℝ 2 f := by
    intro f hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    exact (contDiff_blockEmbed _ 2).comp
      ((contDiff_polarMap 2).comp
        (coordinatePairCLM (e (Sum.inl i)) (e (Sum.inr i))).contDiff)
  have hjets : (polarWordFactors word e x).map UnitaryFactor.jet =
      functions.map (fun f => secondJet (fun i => Pi.single i 1) f x) := by
    simp only [polarWordFactors, functions, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    exact polarFactor_jet_eq_secondJet _ _ _ _ x
  have hfun : (fun y => polarDiskWord word (fun k => y (e (Sum.inl k)))
      (fun k => y (e (Sum.inr k)))) =
      fun y => (functions.map (fun f => f y)).prod := by
    funext y
    simp only [polarDiskWord, diskWord, functions, List.map_ofFn]
    rfl
  rw [hfun]
  change jetProduct ((polarWordFactors word e x).map UnitaryFactor.jet) = _
  rw [hjets]
  exact (secondJet_prod _ functions hfunctions x).symm

end CompactIncidence
