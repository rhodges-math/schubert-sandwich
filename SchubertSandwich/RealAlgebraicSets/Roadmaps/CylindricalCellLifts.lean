import SchubertSandwich.RealAlgebraicSets.Roadmaps.FiberRootGraphs
import SchubertSandwich.RealAlgebraicSets.Roadmaps.RootSectorFormula
import SchubertSandwich.RealAlgebraicSets.Roadmaps.VerticalConnectedSets
import SchubertSandwich.RealAlgebraicSets.Roadmaps.ResidualBlockVectors

/-! # Lifting a connected base through a root or an open sector -/

namespace PolynomialSystems.CoefficientProgram

variable {m D r : ℕ}

/-- The formula for either an ordered root or the sector between neighboring roots. -/
noncomputable def cellFormula (P : CoefficientProgram m D) :
    Fin r ⊕ Fin (r + 1) → OrderedPolynomialFormula (m + 1)
  | .inl j => P.rootFormula.selectRootOrdinal j.val
  | .inr j => P.rootSectorFormula j

/-- The selecting formula represents one point in each cell's fiber. -/
noncomputable def cellSectionFormula (P : CoefficientProgram m D) :
    Fin r ⊕ Fin (r + 1) → OrderedPolynomialFormula (m + 1)
  | .inl j => P.rootFormula.selectRootOrdinal j.val
  | .inr j => P.rootSectorSectionFormula j

end PolynomialSystems.CoefficientProgram

namespace RealAlgebraicSets

open Set PolynomialSystems PolynomiallyDefinableSet CoefficientProgram

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
  {m n D r : ℕ}

/-- Restrict a one-coordinate formula to base points from the given set. -/
noncomputable def liftFiberCell (c : Fin m → K) (formula : OrderedPolynomialFormula (m + n + 1))
    (A : PolynomiallyDefinableSet K n) : PolynomiallyDefinableSet K (n + 1) :=
  (⟨m, c, formula⟩ : PolynomiallyDefinableSet K (n + 1)).inter (A.pullCoordinates Fin.succ)

omit [IsStrictOrderedRing K] [IsRealClosed K] in
/-- A lifted point satisfies the cell formula and has its base point in the set. -/
theorem mem_liftFiberCell_iff (c : Fin m → K) (formula : OrderedPolynomialFormula (m + n + 1))
    (A : PolynomiallyDefinableSet K n) (z : Fin (n + 1) → K) :
    z ∈ (liftFiberCell c formula A).points ↔
      formula.holds (Fin.cons (z 0) (prependVector c n (z ∘ Fin.succ))) ∧
        (z ∘ Fin.succ) ∈ A.points := by
  rw [liftFiberCell, PolynomiallyDefinableSet.mem_inter_iff, mem_pullCoordinates_iff]
  rfl

variable [TopologicalSpace K] [OrderTopology K]

/-- Above a connected base with a fixed root count and joint coefficient
branch, both root graphs and sectors are definably connected. -/
theorem isDefinablyConnected_liftFiberCell (hK : HasQuadraticFactors K)
    (c : Fin m → K) (P : CoefficientProgram (m + n) D) (j : BranchIndex P)
    (A : PolynomiallyDefinableSet K n) (hA : IsDefinablyConnected A.points)
    (hbranch : ∀ x ∈ A.points, (P.branchGuard j).holds (prependVector c n x))
    (hcount : ∀ x ∈ A.points, (P.rootFormula.rootCount r).holds (prependVector c n x))
    (hsep : ∀ x ∈ A.points, (P.polynomial (prependVector c n x)).Separable)
    (i : Fin r ⊕ Fin (r + 1)) :
    IsDefinablyConnected (liftFiberCell c (P.cellFormula i) A).points := by
  let g := prependVector c n
  have hg : Continuous g := by
    apply continuous_pi
    intro l
    rcases mem_originalIndex_or_prependedIndex l with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · simpa only [g, prependVector_originalIndex] using
        (continuous_const : Continuous (fun _ : Fin n → K => c t))
    · simpa only [g, prependVector_prependedIndex] using (continuous_apply t : Continuous
        (fun x : Fin n → K => x t))
  let S := g '' A.points
  have hJ (u : Fin (m + n) → K) (hu : u ∈ S) : (P.branchGuard j).holds u := by
    obtain ⟨x, hx, rfl⟩ := hu
    exact hbranch x hx
  have hN (u : Fin (m + n) → K) (hu : u ∈ S) : (P.rootFormula.rootCount r).holds u := by
    obtain ⟨x, hx, rfl⟩ := hu
    exact hcount x hx
  have hSep (u : Fin (m + n) → K) (hu : u ∈ S) : (P.polynomial u).Separable := by
    obtain ⟨x, hx, rfl⟩ := hu
    exact hsep x hx
  obtain ⟨R, hRcont, hR, hgraph⟩ := exists_sorted_fiber_root_graphs hK P j S hJ hN hSep
  let a (x : Fin n → K) := R (g x)
  have hmap : MapsTo g A.points S := fun x hx => mem_image_of_mem g hx
  have ha (l : Fin r) : ContinuousOn (fun x => a x l) A.points :=
    (hRcont l).comp hg.continuousOn hmap
  have hmono (x : Fin n → K) (hx : x ∈ A.points) : StrictMono (a x) :=
    (hR _ (hmap hx)).1
  have haGraph (x : Fin n → K) (hx : x ∈ A.points) (l : Fin r) (t : K) :
      (P.rootFormula.selectRootOrdinal l.val).holds (Fin.cons t (g x)) ↔ a x l = t :=
    hgraph _ (hmap hx) l t
  cases i with
  | inl l =>
    let G : PolynomiallyDefinableSet K (n + 1) := ⟨m, c, P.rootFormula.selectRootOrdinal l.val⟩
    have hG (x : Fin n → K) (hx : x ∈ A.points) (t : K) :
        Fin.cons t x ∈ G.points ↔ t = a x l := (haGraph x hx l t).trans eq_comm
    have hconnected := isDefinablyConnected_section hA (fun x => a x l) (ha l) G hG
    have he : (liftFiberCell c (P.cellFormula (.inl l)) A).points =
        (fun x => Fin.cons (a x l) x) '' A.points := by
      ext z
      rw [mem_liftFiberCell_iff]
      constructor
      · rintro ⟨hz, hx⟩
        have h := (haGraph (z ∘ Fin.succ) hx l (z 0)).mp hz
        refine ⟨z ∘ Fin.succ, hx, ?_⟩
        exact funext fun k => Fin.cases h (fun _ => rfl) k
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(haGraph x hx l _).mpr rfl, hx⟩
    rw [he]
    exact hconnected
  | inr l =>
    let sample (x : Fin n → K) := rootSectorSection (a x) l
    let G : PolynomiallyDefinableSet K (n + 1) := ⟨m, c, P.rootSectorSectionFormula l⟩
    have hG (x : Fin n → K) (hx : x ∈ A.points) (t : K) : Fin.cons t x ∈ G.points ↔ t = sample x :=
      P.holds_rootSectorSectionFormula (g x) (a x) (haGraph x hx) l t
    have hsample : ContinuousOn sample A.points := continuousOn_rootSectorSection a ha l
    have hconnected := isDefinablyConnected_section hA sample hsample G hG
    have hsector := isDefinablyConnected_of_interval_fibers hK sample hconnected
      (fun x => rootSector (a x) l) (fun x _ => rootSector_ordConnected _ _)
      (fun x hx => rootSectorSection_mem (hmono x hx) l)
    have he : (liftFiberCell c (P.cellFormula (.inr l)) A).points =
        {y : Fin (n + 1) → K |
          (y ∘ Fin.succ) ∈ A.points ∧ y 0 ∈ rootSector (a (y ∘ Fin.succ)) l} := by
      ext z
      rw [mem_liftFiberCell_iff]
      constructor
      · rintro ⟨hz, hx⟩
        exact ⟨hx, (P.holds_rootSectorFormula _ (a (z ∘ Fin.succ)) (haGraph _ hx) l _).mp hz⟩
      · rintro ⟨hx, hz⟩
        exact ⟨(P.holds_rootSectorFormula _ (a (z ∘ Fin.succ)) (haGraph _ hx) l _).mpr hz, hx⟩
    rw [he]
    exact hsector

end RealAlgebraicSets
