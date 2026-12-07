import SchubertSandwich.RealAlgebraicSets.Roadmaps.CylindricalTruthSlices
import SchubertSandwich.RealAlgebraicSets.Roadmaps.FiniteConnectedCovers

/-! # Uniform finite connected descriptions of semialgebraic fibers -/

namespace RealAlgebraicSets

open Set PolynomialSystems PolynomiallyDefinableSet CoefficientProgram
open scoped Classical

universe u

variable {m n : ℕ}

/-- A finite list of formulas whose nonempty members are connected and
cover the given formula for every assignment to the parameter block. -/
structure UniformDefinableConnectedCover (F : OrderedPolynomialFormula (m + n)) where
  /-- Number of formulas in the list. -/
  count : ℕ
  /-- The description of each member, with the original free coordinates. -/
  formula : Fin count → OrderedPolynomialFormula (m + n)
  /-- Pointwise cover with parameters fixed. -/
  covers : ∀ {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K],
    HasQuadraticFactors K → ∀ (c : Fin m → K) (x : Fin n → K),
      F.holds (prependVector c n x) ↔ ∃ i, (formula i).holds (prependVector c n x)
  /-- Nonempty cover members give connected subsets of their fiber. -/
  connected : ∀ {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K],
    HasQuadraticFactors K → ∀ (c : Fin m → K) (i : Fin count),
      (∃ x : Fin n → K, (formula i).holds (prependVector c n x)) →
      IsDefinablyConnected {x : Fin n → K | (formula i).holds (prependVector c n x)}

private def cover_no_coordinates (F : OrderedPolynomialFormula (m + 0)) :
    UniformDefinableConnectedCover.{u} F where
  count := 1
  formula := fun _ => F
  covers := fun _ _ _ => ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩
  connected := by
    intro K _ _ _ _ _ c _ h
    refine ⟨h, ?_⟩
    rintro U V hU hV hcover hd ⟨x, hx⟩ ⟨y, hy⟩
    have he : x = y := funext fun i => Fin.elim0 i
    exact disjoint_left.mp hd (he ▸ hx) hy

private noncomputable def fiberDegree (f : PolynomialSignTree (m + n + 1)) : ℕ :=
  Finset.univ.sup fun j : Fin f.atomPolynomials.length =>
    (MvPolynomial.finSuccEquiv ℤ (m + n) (f.atomPolynomials.get j)).natDegree

private theorem fiberDegree_le (f : PolynomialSignTree (m + n + 1)) (p : MvPolynomial (Fin (m +
    n + 1)) ℤ)
    (hp : p ∈ f.atomPolynomials) :
    (MvPolynomial.finSuccEquiv ℤ (m + n) p).natDegree ≤ fiberDegree f := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hp
  rw [← hi]
  exact Finset.le_sup (f := fun j : Fin f.atomPolynomials.length =>
    (MvPolynomial.finSuccEquiv ℤ (m + n) (f.atomPolynomials.get j)).natDegree) (Finset.mem_univ i)

private abbrev FiberCellIndices (f : PolynomialSignTree (m + n + 1)) :=
  Σ _j : BranchIndex (f.jointFiberProgram (fiberDegree f)),
    Σ r : Fin (fiberDegree f * f.atomPolynomials.length + 1), Fin r.val ⊕ Fin (r.val + 1)

private noncomputable def baseCellFormula (f : PolynomialSignTree (m + n + 1))
    (j : FiberCellIndices f) : OrderedPolynomialFormula (m + n) :=
  f.trueCellBase (fiberDegree f) j.1 j.2.2

private noncomputable def liftedCellFormula
    (f : PolynomialSignTree (m + n + 1)) (j : FiberCellIndices f)
    (B : OrderedPolynomialFormula (m + n)) : OrderedPolynomialFormula (m + n + 1) :=
  .conj ((f.jointFiberProgram (fiberDegree f)).cellFormula j.2.2) (B.rename Fin.succ)

private theorem holds_liftedCellFormula {K : Type u} [Field K] [LinearOrder K]
    (f : PolynomialSignTree (m + n + 1)) (j : FiberCellIndices f)
    (B : OrderedPolynomialFormula (m + n)) (c : Fin m → K) (z : Fin (n + 1) → K) :
    (liftedCellFormula f j B).holds (prependVector c (n + 1) z) ↔
      ((f.jointFiberProgram (fiberDegree f)).cellFormula j.2.2).holds
        (Fin.cons (z 0) (prependVector c n (z ∘ Fin.succ))) ∧
        B.holds (prependVector c n (z ∘ Fin.succ)) := by
  change ((f.jointFiberProgram (fiberDegree f)).cellFormula j.2.2).holds
    (Fin.cons (z 0) (prependVector c n (z ∘ Fin.succ))) ∧
      (B.rename Fin.succ).holds (Fin.cons (z 0) (prependVector c n (z ∘ Fin.succ))) ↔ _
  rw [OrderedPolynomialFormula.rename_holds, Fin.cons_comp_succ]

private theorem isConnected_liftedCellFormula {K : Type u}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
    [TopologicalSpace K] [OrderTopology K] (hK : HasQuadraticFactors K)
    (f : PolynomialSignTree (m + n + 1)) (j : FiberCellIndices f)
    (B : OrderedPolynomialFormula (m + n)) (c : Fin m → K)
    (hB : ∀ x : Fin n → K, B.holds (prependVector c n x) →
      (baseCellFormula f j).holds (prependVector c n x))
    (hconn : IsDefinablyConnected {x : Fin n → K | B.holds (prependVector c n x)}) :
    IsDefinablyConnected {z : Fin (n + 1) → K |
      (liftedCellFormula f j B).holds (prependVector c (n + 1) z)} := by
  let P := f.jointFiberProgram (fiberDegree f)
  let A : PolynomiallyDefinableSet K n := ⟨m, c, B⟩
  have hb (x : Fin n → K) (hx : x ∈ A.points) : (P.branchGuard j.1).holds (prependVector c n x) :=
    (hB x hx).1
  have hr (x : Fin n → K) (hx : x ∈ A.points) : (P.rootFormula.rootCount j.2.1.val).holds
    (prependVector c n x) :=
    (hB x hx).2.1
  have hsep (x : Fin n → K) (_ : x ∈ A.points) : (P.polynomial (prependVector c n x)).Separable :=
    (jointRootPolynomial_squarefree_spec (f.fiberPrograms (fiberDegree f)) (prependVector c n x)).1
  have h := isDefinablyConnected_liftFiberCell hK c P j.1 A hconn hb hr hsep j.2.2
  have he : {z : Fin (n + 1) → K | (liftedCellFormula f j B).holds (prependVector c (n + 1) z)} =
      (liftFiberCell c (P.cellFormula j.2.2) A).points := by
    ext z
    exact (holds_liftedCellFormula f j B c z).trans
      (mem_liftFiberCell_iff c (P.cellFormula j.2.2) A z).symm
  exact he.symm ▸ h

private noncomputable def uniform_cover_succ (F : OrderedPolynomialFormula (m + n + 1))
    (C : ∀ j : FiberCellIndices F.eliminate, UniformDefinableConnectedCover.{u}
      (baseCellFormula F.eliminate j)) :
    UniformDefinableConnectedCover.{u} (n := n + 1) F := by
  let f := F.eliminate
  let I := FiberCellIndices f
  let J := Σ i : I, Fin (C i).count
  let e := (Fintype.equivFin J).symm
  let members (j : Fin (Fintype.card J)) :=
    liftedCellFormula f (e j).1 ((C (e j).1).formula (e j).2)
  refine ⟨Fintype.card J, members, ?_, ?_⟩
  · intro K _ _ _ _ hK c z
    let : TopologicalSpace K := Preorder.topology K
    let : OrderTopology K := ⟨rfl⟩
    let x := z ∘ Fin.succ
    let env := prependVector c n x
    let t := z 0
    have hdeg : ∀ p ∈ f.atomPolynomials, (MvPolynomial.finSuccEquiv ℤ (m + n) p).natDegree ≤
      fiberDegree f :=
      fun p => fiberDegree_le f p
    rw [← F.holds_eliminate hK]
    change f.holds (Fin.cons t env) ↔ ∃ j, (members j).holds (prependVector c (n + 1) z)
    constructor
    · intro hz
      obtain ⟨j, r, i, hbase, ht⟩ := f.exists_trueFiberCell hK (fiberDegree f) hdeg env t hz
      let k : I := ⟨j, r, i⟩
      obtain ⟨l, hl⟩ := ((C k).covers hK c x).mp hbase
      refine ⟨e.symm ⟨k, l⟩, ?_⟩
      dsimp only [members]
      rw [e.apply_symm_apply]
      exact (holds_liftedCellFormula f k _ c z).mpr ⟨ht, hl⟩
    · rintro ⟨j, hj⟩
      let k := e j
      obtain ⟨hpt, hb⟩ := (holds_liftedCellFormula f k.1 ((C k.1).formula k.2) c z).mp hj
      have hbase := ((C k.1).covers hK c x).mpr ⟨k.2, hb⟩
      exact f.holds_of_trueCellBase hK (fiberDegree f) hdeg env k.1.1 k.1.2.2 hbase t hpt
  · intro K _ _ _ _ hK c j hne
    let : TopologicalSpace K := Preorder.topology K
    let : OrderTopology K := ⟨rfl⟩
    let k := e j
    let B := (C k.1).formula k.2
    obtain ⟨z, hz⟩ := hne
    have hB := (holds_liftedCellFormula f k.1 B c z).mp hz
    exact isConnected_liftedCellFormula hK f k.1 B c
      (fun x hx => ((C k.1).covers hK c x).mpr ⟨k.2, hx⟩)
      ((C k.1).connected hK c k.2 ⟨z ∘ Fin.succ, hB.2⟩)

/-- Cylindrical sign decomposition supplies a uniform finite cover in
any number of free point coordinates. -/
noncomputable def uniformDefinableConnectedCover (F : OrderedPolynomialFormula (m + n)) :
    UniformDefinableConnectedCover.{u} F := by
  induction n with
  | zero => exact cover_no_coordinates F
  | succ n ih =>
    exact uniform_cover_succ F (fun j => ih (baseCellFormula F.eliminate j))

end RealAlgebraicSets
