import SchubertSandwich.RealAlgebraicSets.Roadmaps.UniformDefinableComponents

/-! # A finite enumeration of distinct definable components -/

namespace RealAlgebraicSets

open Set PolynomialSystems

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] {n : ℕ}

/-- Every definable set admits a finite cover by its distinct definable
components, each with a polynomial description. -/
theorem exists_finite_definable_component_cover (hK : HasQuadraticFactors K)
    (A : PolynomiallyDefinableSet K n) :
    ∃ c : ℕ, ∃ C : Fin c → PolynomiallyDefinableSet K n,
      (∀ i, IsDefinableComponent A.points (C i).points) ∧
      Function.Injective (fun i => (C i).points) ∧ (⋃ i, (C i).points) = A.points := by
  classical
  let U := uniformDefinableConnectedCover.{u} A.formula
  let cells (i : Fin U.count) : PolynomiallyDefinableSet K n :=
    ⟨A.parameterCount, A.parameters, U.formula i⟩
  have hCover (x : Fin n → K) : x ∈ A.points ↔ ∃ i, x ∈ (cells i).points :=
    U.covers hK A.parameters x
  let J := {i : Fin U.count // (cells i).points.Nonempty}
  have hcomp (i : J) : ∃ P : PolynomiallyDefinableSet K n,
      (cells i.val).points ⊆ P.points ∧ IsDefinableComponent A.points P.points := by
    obtain ⟨x, hx⟩ := i.property
    have hxA := (hCover x).mpr ⟨i.val, hx⟩
    obtain ⟨P, hxP, hP⟩ := U.exists_component hK A.parameters x hxA
    have hsub : (cells i.val).points ⊆ A.points := fun z hz => (hCover z).mpr ⟨i.val, hz⟩
    have hconn := U.connected hK A.parameters i.val i.property
    exact ⟨P, hP.2.2 _ hsub hconn ⟨x, hxP, hx⟩, hP⟩
  choose C hcells hC using hcomp
  let entries : Finset (Set (Fin n → K)) := Finset.univ.image fun i : J => (C i).points
  have hentries (s : entries) : ∃ i : J, (C i).points = s.val := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp s.property
    exact ⟨i, hi⟩
  choose representative hrepr using hentries
  let c := Fintype.card entries
  let e : Fin c ≃ entries := (Fintype.equivFin entries).symm
  let D (i : Fin c) := C (representative (e i))
  have hD (i : Fin c) : (D i).points = (e i).val := hrepr (e i)
  refine ⟨c, D, fun i => hC (representative (e i)), ?_, ?_⟩
  · intro i j he
    apply e.injective
    exact Subtype.val_injective ((hD i).symm.trans (he.trans (hD j)))
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact (hC (representative (e i))).1 hi
    · intro hx
      obtain ⟨i, hi⟩ := (hCover x).mp hx
      let j : J := ⟨i, ⟨x, hi⟩⟩
      let s : entries := ⟨(C j).points, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
      refine mem_iUnion.mpr ⟨e.symm s, ?_⟩
      rw [hD, e.apply_symm_apply]
      exact hcells j hi

end RealAlgebraicSets
