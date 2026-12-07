import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableSetOperations
import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableIntervals

/-! # Definably continuous graphs and paths -/

namespace RealAlgebraicSets

open Set PolynomialSystems PolynomiallyDefinableSet

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m n : ℕ}

/-- Continuity for the product of the ordered field's interval neighborhoods. -/
def BoxContinuousOn (f : (Fin m → K) → (Fin n → K)) (A : Set (Fin m → K)) : Prop :=
  ∀ x ∈ A, ∀ ε > 0, ∃ δ > 0, ∀ y ∈ A,
    (∀ i, |y i - x i| < δ) → ∀ j, |f y j - f x j| < ε

/-- A polynomial description of the graph on the given domain. -/
def DescribesGraph (T : PolynomiallyDefinableSet K (m + n))
    (f : (Fin m → K) → (Fin n → K)) (A : Set (Fin m → K)) : Prop :=
  ∀ x ∈ A, ∀ y : Fin n → K, prependVector x n y ∈ T.points ↔ y = f x

private noncomputable def graphPreimage (T : PolynomiallyDefinableSet K (m + n))
    (U : PolynomiallyDefinableSet K n) : PolynomiallyDefinableSet K m :=
  (T.inter (U.pullCoordinates (prependedIndex m n))).projectFirst

omit [IsStrictOrderedRing K] in
private theorem mem_graphPreimage_iff {T : PolynomiallyDefinableSet K (m + n)}
    {f : (Fin m → K) → (Fin n → K)} {A : Set (Fin m → K)} (hg : DescribesGraph T f A)
    (U : PolynomiallyDefinableSet K n) {x : Fin m → K} (hx : x ∈ A) :
    x ∈ (graphPreimage T U).points ↔ f x ∈ U.points := by
  rw [graphPreimage, mem_projectFirst_iff]
  simp only [PolynomiallyDefinableSet.mem_inter_iff, mem_pullCoordinates_iff, hg x hx]
  have h (y : Fin n → K) : prependVector x n y ∘ prependedIndex m n = y :=
    funext fun i => prependVector_prependedIndex _ _ _ _
  simp only [h]
  exact ⟨fun ⟨y, hy, hm⟩ => hy ▸ hm, fun hm => ⟨f x, rfl, hm⟩⟩

omit [IsStrictOrderedRing K] in
/-- A definably continuous map with a definable graph sends definably
connected sets to definably connected sets. -/
theorem IsDefinablyConnected.image_of_definable_graph
    {T : PolynomiallyDefinableSet K (m + n)} {f : (Fin m → K) → (Fin n → K)}
    {A : Set (Fin m → K)} (hA : IsDefinablyConnected A)
    (hf : BoxContinuousOn f A) (hg : DescribesGraph T f A) :
    IsDefinablyConnected (f '' A) := by
  refine ⟨hA.1.image f, ?_⟩
  intro U V hU hV hcover hdisj hneU hneV
  let U' := graphPreimage T U
  let V' := graphPreimage T V
  have hpre (S : PolynomiallyDefinableSet K n)
      (hS : BoxOpenWithin (f '' A) S.points) : BoxOpenWithin A (graphPreimage T S).points := by
    intro x hx
    have hgraph := (mem_graphPreimage_iff hg S hx.1).mp hx.2
    obtain ⟨ε, hε, hs⟩ := hS (f x) ⟨mem_image_of_mem f hx.1, hgraph⟩
    obtain ⟨δ, hδ, hy⟩ := hf x hx.1 ε hε
    exact ⟨δ, hδ, fun y hyA hnear =>
      (mem_graphPreimage_iff hg S hyA).mpr (hs _ (mem_image_of_mem f hyA) (hy y hyA hnear))⟩
  have hcover' : A ⊆ U'.points ∪ V'.points := by
    intro x hx
    rcases hcover (mem_image_of_mem f hx) with hleft | hright
    · exact Or.inl ((mem_graphPreimage_iff hg U hx).mpr hleft)
    · exact Or.inr ((mem_graphPreimage_iff hg V hx).mpr hright)
  have hdisj' : Disjoint (A ∩ U'.points) (A ∩ V'.points) := by
    apply Set.disjoint_left.mpr
    intro x hleft hright
    have hfx := mem_image_of_mem f hleft.1
    exact Set.disjoint_left.mp hdisj
      ⟨hfx, (mem_graphPreimage_iff hg U hleft.1).mp hleft.2⟩
      ⟨hfx, (mem_graphPreimage_iff hg V hright.1).mp hright.2⟩
  have hnonempty (S : PolynomiallyDefinableSet K n) (h : (f '' A ∩ S.points).Nonempty) :
      (A ∩ (graphPreimage T S).points).Nonempty := by
    obtain ⟨z, ⟨x, hx, rfl⟩, hz⟩ := h
    exact ⟨x, hx, (mem_graphPreimage_iff hg S hx).mpr hz⟩
  exact hA.2 U' V' (hpre U hU) (hpre V hV) hcover' hdisj'
    (hnonempty U hneU) (hnonempty V hneV)

/-- The unit interval represented by vectors with one coordinate. -/
def unitCoordinateInterval (K : Type*) [Field K] [LinearOrder K] : Set (Fin 1 → K) :=
  {x | x 0 ∈ Icc 0 1}

/-- A path on the unit interval with a definable graph. -/
structure DefinablePath (A : Set (Fin n → K)) (x y : Fin n → K) where
  /-- The map on one coordinate, restricted to the unit interval below. -/
  path : (Fin 1 → K) → (Fin n → K)
  /-- Polynomial description of the graph. -/
  graph : PolynomiallyDefinableSet K (1 + n)
  /-- The description agrees with the path on its domain. -/
  describesGraph : DescribesGraph graph path (unitCoordinateInterval K)
  /-- Continuity with respect to box neighborhoods. -/
  continuousOn : BoxContinuousOn path (unitCoordinateInterval K)
  /-- The whole path stays in the ambient region. -/
  mapsTo : MapsTo path (unitCoordinateInterval K) A
  /-- Value at parameter zero. -/
  atZero : path (fun _ => 0) = x
  /-- Value at parameter one. -/
  atOne : path (fun _ => 1) = y

end RealAlgebraicSets
