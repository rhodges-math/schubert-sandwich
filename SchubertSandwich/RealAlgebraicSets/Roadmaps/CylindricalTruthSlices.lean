import SchubertSandwich.RealAlgebraicSets.Roadmaps.CylindricalCellLifts
import SchubertSandwich.RealAlgebraicSets.Roadmaps.FiberSectorSigns

/-! # Base slices on which a fiber cell belongs to a sign formula -/

namespace PolynomialSystems.PolynomialSignTree

open Set Polynomial RealAlgebraicSets CoefficientProgram

variable {m D r : ℕ}

/-- A base slice fixes a joint coefficient branch, the number of roots,
and truth of the sign formula at the section of the indicated cell. -/
noncomputable def trueCellBase (F : PolynomialSignTree (m + 1)) (D : ℕ)
    (j : BranchIndex (F.jointFiberProgram D)) (i : Fin r ⊕ Fin (r + 1)) :
    OrderedPolynomialFormula m :=
  let P := F.jointFiberProgram D
  .conj (P.branchGuard j) (.conj (P.rootFormula.rootCount r)
    (.exists' (.conj (P.cellSectionFormula i) (.quantifierFree F))))

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
  [TopologicalSpace K] [OrderTopology K]

omit [IsRealClosed K] [TopologicalSpace K] [OrderTopology K] in
private theorem jointFiber_separable (F : PolynomialSignTree (m + 1)) (D : ℕ) (x : Fin m → K) :
    ((F.jointFiberProgram D).polynomial x).Separable :=
  (jointRootPolynomial_squarefree_spec (F.fiberPrograms D) x).1

omit [IsRealClosed K] [TopologicalSpace K] [OrderTopology K] in
private theorem rootCount_of_card (P : CoefficientProgram m D) (x : Fin m → K)
    (h : P.polynomial x ≠ 0) :
    ∃ r : Fin (D + 1), (P.rootFormula.rootCount r.val).holds x := by
  classical
  let p := P.polynomial x
  let s := p.roots.toFinset
  have hcard : s.card ≤ D := (Multiset.toFinset_card_le (m := p.roots)).trans
    ((Polynomial.card_roots' p).trans (P.natDegree_polynomial_le x))
  let r : Fin (D + 1) := ⟨s.card, Nat.lt_succ_of_le hcard⟩
  let e : Fin r.val ≃o s := s.orderIsoOfFin rfl
  refine ⟨r, (OrderedPolynomialFormula.holds_rootCount P.rootFormula r.val x).mpr ?_⟩
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun i => ?_, fun t ht => ?_⟩
  · exact (P.holds_rootFormula x _).mpr ((mem_roots h).mp (Multiset.mem_toFinset.mp (e i).property))
  · have hts : t ∈ s := Multiset.mem_toFinset.mpr
      ((mem_roots h).mpr ((P.holds_rootFormula x t).mp ht))
    exact ⟨e.symm ⟨t, hts⟩, congrArg Subtype.val (e.apply_symm_apply ⟨t, hts⟩)⟩

private theorem fiberRootDataAt (hK : HasQuadraticFactors K) (P : CoefficientProgram m D)
    (x : Fin m → K) (j : BranchIndex P)
    (hj : (P.branchGuard j).holds x) (hc : (P.rootFormula.rootCount r).holds x)
    (hS : (P.polynomial x).Separable) :
    ∃ R : Fin r → K, StrictMono R ∧
      (∀ t, (P.polynomial x).IsRoot t → ∃ i, R i = t) ∧
      ∀ i t, (P.rootFormula.selectRootOrdinal i.val).holds (Fin.cons t x) ↔ R i = t := by
  obtain ⟨R, _, hR, hGraph⟩ := exists_sorted_fiber_root_graphs hK P j ({x} : Set (Fin m → K))
    (fun y hy => (mem_singleton_iff.mp hy).symm ▸ hj)
    (fun y hy => (mem_singleton_iff.mp hy).symm ▸ hc)
    (fun y hy => (mem_singleton_iff.mp hy).symm ▸ hS)
  exact ⟨R x, (hR x (mem_singleton x)).1, (hR x (mem_singleton x)).2.2, hGraph x (mem_singleton x)⟩

/-- If a cell's section satisfies the sign tree, every point of that
cell satisfies it. -/
theorem holds_of_trueCellBase (hK : HasQuadraticFactors K)
    (F : PolynomialSignTree (m + 1)) (D : ℕ)
    (hD : ∀ p ∈ F.atomPolynomials, (MvPolynomial.finSuccEquiv ℤ m p).natDegree ≤ D)
    (x : Fin m → K) (j : BranchIndex (F.jointFiberProgram D))
    (i : Fin r ⊕ Fin (r + 1)) (hbase : (F.trueCellBase D j i).holds x)
    (t : K) (ht : ((F.jointFiberProgram D).cellFormula i).holds (Fin.cons t x)) :
    F.holds (Fin.cons t x) := by
  let P := F.jointFiberProgram D
  obtain ⟨hb, hc, u, hu, huF⟩ := hbase
  obtain ⟨R, hmono, hfull, hGraph⟩ := fiberRootDataAt hK P x j hb hc (jointFiber_separable F D x)
  cases i with
  | inl i =>
    have h₁ := (hGraph i t).mp ht
    have h₂ := (hGraph i u).mp hu
    rwa [← h₁, h₂]
  | inr i =>
    have hT := (P.holds_rootSectorFormula x R hGraph i t).mp ht
    have hU := (P.holds_rootSectorSectionFormula x R hGraph i u).mp hu
    have hU' : u ∈ rootSector R i := hU.symm ▸ rootSectorSection_mem hmono i
    exact (F.holds_same_on_fiber_sector hK hD x R hfull i hU' hT).mp huF

/-- A point satisfying the sign tree lies over one of the base slices
in the selected cell. -/
theorem exists_trueFiberCell (hK : HasQuadraticFactors K)
    (F : PolynomialSignTree (m + 1)) (D : ℕ)
    (hD : ∀ p ∈ F.atomPolynomials, (MvPolynomial.finSuccEquiv ℤ m p).natDegree ≤ D)
    (x : Fin m → K) (t : K) (ht : F.holds (Fin.cons t x)) :
    let P := F.jointFiberProgram D
    ∃ (j : BranchIndex P) (r : Fin (D * F.atomPolynomials.length + 1))
      (i : Fin r.val ⊕ Fin (r.val + 1)), (F.trueCellBase D j i).holds x ∧
        (P.cellFormula i).holds (Fin.cons t x) := by
  let P := F.jointFiberProgram D
  have hsep := jointFiber_separable F D x
  obtain ⟨j, hj⟩ := P.exists_branchGuard x
  obtain ⟨r, hr⟩ := rootCount_of_card P x hsep.ne_zero
  obtain ⟨R, hmono, hfull, hGraph⟩ := fiberRootDataAt hK P x j hj hr hsep
  by_cases hroot : ∃ i, R i = t
  · obtain ⟨i, hi⟩ := hroot
    exact ⟨j, r, .inl i, ⟨hj, hr, t, (hGraph i t).mpr hi, ht⟩, (hGraph i t).mpr hi⟩
  · obtain ⟨i, hi⟩ := exists_mem_sector_of_not_root hmono t (fun j hj => hroot ⟨j, hj.symm⟩)
    let u := rootSectorSection R i
    have hu : u ∈ rootSector R i := rootSectorSection_mem hmono i
    have huF := (F.holds_same_on_fiber_sector hK hD x R hfull i hi hu).mp ht
    exact ⟨j, r, .inr i, ⟨hj, hr, u, (P.holds_rootSectorSectionFormula x R hGraph i u).mpr rfl,
      huF⟩,
      (P.holds_rootSectorFormula x R hGraph i t).mpr hi⟩

end PolynomialSystems.PolynomialSignTree
