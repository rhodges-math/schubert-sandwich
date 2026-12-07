import SchubertSandwich.RealAlgebraicSets.Roadmaps.UniformCylindricalCovers
import SchubertSandwich.RealAlgebraicSets.Roadmaps.BoxClosureFormula
import SchubertSandwich.RealAlgebraicSets.Roadmaps.FiniteGraphFormula

/-! # A uniform first-order description of the component relation -/

namespace RealAlgebraicSets.UniformDefinableConnectedCover

open Set PolynomialSystems OrderedPolynomialFormula PolynomiallyDefinableSet

universe u

variable {m n : ℕ} {F : OrderedPolynomialFormula (m + n)}

/-- Select a closure contact between two members of a fixed uniform cover. -/
noncomputable def contactFormula (C : UniformDefinableConnectedCover.{u} F)
    (i j : Fin C.count) : OrderedPolynomialFormula m :=
  closureIncidence (C.formula i) (C.formula j)

/-- The two point blocks belong to the same component of a fiber. -/
noncomputable def componentFormula (C : UniformDefinableConnectedCover.{u} F) :
    OrderedPolynomialFormula (m + n + n) :=
  let left := originalIndex (m + n) n
  let param := left ∘ originalIndex m n
  let right := prependVector param n (prependedIndex (m + n) n)
  .anyFin C.count fun i => .anyFin C.count fun j =>
    .conj ((C.formula i).rename left) (.conj ((C.formula j).rename right)
      ((graphEquivalence C.contactFormula i j).rename param))

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

private def asCover (C : UniformDefinableConnectedCover.{u} F) (c : Fin m → K)
    (i : Fin C.count) : PolynomiallyDefinableSet K n := ⟨m, c, C.formula i⟩

omit [IsRealClosed K] in
private theorem holds_componentFormula_iff_graph (C : UniformDefinableConnectedCover.{u} F)
    (c : Fin m → K) (x y : Fin n → K) :
    (C.componentFormula).holds (prependVector (prependVector c n x) n y) ↔
      ∃ i j, x ∈ (C.asCover c i).points ∧ y ∈ (C.asCover c j).points ∧
        Relation.EqvGen (coverClosureContact (C.asCover c)) i j := by
  let left := originalIndex (m + n) n
  let param := left ∘ originalIndex m n
  let right := prependVector param n (prependedIndex (m + n) n)
  let a := prependVector (prependVector c n x) n y
  have hl : a ∘ left = prependVector c n x := funext fun i => prependVector_originalIndex _ _ _ _
  have hp : a ∘ param = c := by
    rw [← Function.comp_assoc, hl]
    exact funext fun i => prependVector_originalIndex _ _ _ _
  have hr : a ∘ right = prependVector c n y := by
    rw [show right = prependVector param n (prependedIndex (m + n) n) from rfl,
      ← prependVector_comp, hp]
    congr 1
    exact funext fun i => prependVector_prependedIndex _ _ _ _
  have hh (i j : Fin C.count) :
      (C.contactFormula i j).holds c ↔ coverClosureContact (C.asCover c) i j :=
    holds_closureIncidence (C.formula i) (C.formula j) c
  unfold componentFormula
  rw [holds_anyFin]
  apply exists_congr
  intro i
  rw [holds_anyFin]
  apply exists_congr
  intro j
  change ((C.formula i).rename left).holds a ∧ ((C.formula j).rename right).holds a ∧
      ((graphEquivalence C.contactFormula i j).rename param).holds a ↔ _
  rw [rename_holds, rename_holds, rename_holds, hl, hr, hp, holds_graphEquivalence]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact ⟨Relation.EqvGen.mono (fun a b => (hh a b).mp) i j,
    Relation.EqvGen.mono (fun a b => (hh a b).mpr) i j⟩

/-- The component formula describes exactly the pairs of points in one
definably connected component of the fiber. -/
theorem holds_componentFormula (hK : HasQuadraticFactors K) (C : UniformDefinableConnectedCover.{u}
    F)
    (c : Fin m → K) (x y : Fin n → K) :
    C.componentFormula.holds (prependVector (prependVector c n x) n y) ↔
      ∃ S : PolynomiallyDefinableSet K n, x ∈ S.points ∧ y ∈ S.points ∧
        IsDefinableComponent {z : Fin n → K | F.holds (prependVector c n z)} S.points := by
  rw [holds_componentFormula_iff_graph]
  let A := {z : Fin n → K | F.holds (prependVector c n z)}
  let cells := C.asCover c
  have hcover : (⋃ i, (cells i).points) = A := by
    ext z
    rw [mem_iUnion]
    exact (C.covers hK c z).symm
  have hconn (i : Fin C.count) (hn : (cells i).points.Nonempty) : IsDefinablyConnected
    (cells i).points :=
    C.connected hK c i hn
  constructor
  · rintro ⟨i, j, hx, hy, hij⟩
    obtain ⟨S, hS, hcomp⟩ := exists_component_union_of_finite_cover cells hconn i ⟨x, hx⟩
    refine ⟨S, ?_, ?_, ?_⟩
    · rw [hS]
      exact mem_iUnion₂.mpr ⟨i, (mem_componentIndices cells i i).mpr (.refl i), hx⟩
    · rw [hS]
      exact mem_iUnion₂.mpr ⟨j, (mem_componentIndices cells i j).mpr hij, hy⟩
    · change IsDefinableComponent A S.points
      exact hcover ▸ hcomp
  · rintro ⟨S, hx, hy, hS⟩
    have hxA : x ∈ A := hS.1 hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm ▸ hxA)
    obtain ⟨U, hU, hcomp⟩ := exists_component_union_of_finite_cover cells hconn i ⟨x, hi⟩
    have hxU : x ∈ U.points := by
      rw [hU]
      exact mem_iUnion₂.mpr ⟨i, (mem_componentIndices cells i i).mpr (.refl i), hi⟩
    have hSA : S.points ⊆ A := hS.1
    have hsub := hcomp.2.2 S.points (hcover.symm ▸ hSA) hS.2.1 ⟨x, hxU, hx⟩
    have hyU := hsub hy
    rw [hU] at hyU
    obtain ⟨j, hji, hj⟩ := mem_iUnion₂.mp hyU
    exact ⟨i, j, hi, hj, (mem_componentIndices cells i j).mp hji⟩

/-- Every point belongs to a definable component of its fiber. -/
theorem exists_component (hK : HasQuadraticFactors K) (C : UniformDefinableConnectedCover.{u} F)
    (c : Fin m → K) (x : Fin n → K) (hx : F.holds (prependVector c n x)) :
    ∃ S : PolynomiallyDefinableSet K n, x ∈ S.points ∧
      IsDefinableComponent {z : Fin n → K | F.holds (prependVector c n z)} S.points := by
  let cells := C.asCover c
  have hcover : (⋃ i, (cells i).points) = {z : Fin n → K | F.holds (prependVector c n z)} := by
    ext z
    rw [mem_iUnion]
    exact (C.covers hK c z).symm
  obtain ⟨i, hi⟩ := (C.covers hK c x).mp hx
  obtain ⟨S, hS, hc⟩ := exists_component_union_of_finite_cover cells
    (fun j hn => C.connected hK c j hn) i ⟨x, hi⟩
  exact ⟨S, hS.symm ▸ mem_iUnion₂.mpr ⟨i, (mem_componentIndices cells i i).mpr (.refl i), hi⟩,
    hcover ▸ hc⟩

end RealAlgebraicSets.UniformDefinableConnectedCover
