import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableClosedCover
import SchubertSandwich.RealAlgebraicSets.Roadmaps.ContinuousBoxMaps
import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableIntervals

/-! # Connected sections and fibers over a definably connected base -/

namespace RealAlgebraicSets

open Set PolynomialSystems PolynomiallyDefinableSet

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}

omit [IsStrictOrderedRing K] in
private noncomputable def graphOfScalarFiber (x : Fin n → K) :
    PolynomiallyDefinableSet K (1 + (n + 1)) :=
  let d := 1 + (n + 1)
  let param := originalIndex n d
  let free := prependedIndex n d
  let input := free (originalIndex 1 (n + 1) 0)
  let output := free ∘ prependedIndex 1 (n + 1)
  ⟨n, x, .conj (.coordinateEq (output 0) input)
    (.allFin n fun i => .coordinateEq (output i.succ) (param i))⟩

omit [IsStrictOrderedRing K] in
private theorem graphOfScalarFiber_spec (x : Fin n → K) (v : Fin 1 → K) (z : Fin (n + 1) → K) :
    prependVector v (n + 1) z ∈ (graphOfScalarFiber x).points ↔ z = Fin.cons (v 0) x := by
  let d := 1 + (n + 1)
  let param := originalIndex n d
  let free := prependedIndex n d
  let input := free (originalIndex 1 (n + 1) 0)
  let output := free ∘ prependedIndex 1 (n + 1)
  let env := prependVector x d (prependVector v (n + 1) z)
  change (OrderedPolynomialFormula.conj (.coordinateEq (output 0) input)
    (.allFin n fun i => .coordinateEq (output i.succ) (param i))).holds env ↔ _
  simp only [env, input, output, param, free, Function.comp_apply, OrderedPolynomialFormula.holds,
    OrderedPolynomialFormula.holds_coordinateEq, OrderedPolynomialFormula.holds_allFin,
    prependVector_originalIndex, prependVector_prependedIndex]
  constructor
  · rintro ⟨h₀, hs⟩
    exact funext fun j => Fin.cases h₀ hs j
  · intro h
    subst z
    exact ⟨rfl, fun _ => rfl⟩

/-- A vertical closed interval is definably connected. -/
theorem isDefinablyConnected_verticalInterval [IsRealClosed K] (hK : HasQuadraticFactors K)
    (x : Fin n → K) {a b : K} (hab : a ≤ b) :
    IsDefinablyConnected ((fun v : Fin 1 → K => Fin.cons (v 0) x) '' {v | v 0 ∈ Icc a b}) := by
  let W : Set (Fin 1 → K) := {v | v 0 ∈ Icc a b}
  apply (isDefinablyConnected_closedInterval hK hab).image_of_definable_graph
    (T := graphOfScalarFiber x)
  · intro v hv ε hε
    refine ⟨ε, hε, fun u hu hnear j => ?_⟩
    refine Fin.cases (hnear 0) (fun i => ?_) j
    change |x i - x i| < ε
    simpa only [sub_self, abs_zero] using hε
  · exact fun v hv y => graphOfScalarFiber_spec x v y

omit [IsStrictOrderedRing K] in
private noncomputable def agreesOnBase (n : ℕ) : PolynomiallyDefinableSet K (n + (n + 1)) :=
  let d := n + (n + 1)
  let inIdx := prependedIndex 0 d ∘ originalIndex n (n + 1)
  let outIdx := prependedIndex 0 d ∘ prependedIndex n (n + 1)
  ⟨0, Fin.elim0, .allFin n fun i => .coordinateEq (inIdx i) (outIdx i.succ)⟩

omit [IsStrictOrderedRing K] in
private theorem mem_agreesOnBase (x : Fin n → K) (z : Fin (n + 1) → K) :
    prependVector x (n + 1) z ∈ (agreesOnBase n).points ↔ ∀ i, z i.succ = x i := by
  change (OrderedPolynomialFormula.allFin n fun i =>
    .coordinateEq (prependedIndex 0 (n + (n + 1)) (originalIndex n (n + 1) i))
      (prependedIndex 0 (n + (n + 1)) (prependedIndex n (n + 1) i.succ))).holds
        (prependVector Fin.elim0 (n + (n + 1)) (prependVector x (n + 1) z)) ↔ _
  simp only [OrderedPolynomialFormula.holds_allFin, OrderedPolynomialFormula.holds_coordinateEq,
    prependVector_prependedIndex, prependVector_originalIndex]
  exact forall_congr' fun _ => eq_comm

variable [TopologicalSpace K] [OrderTopology K]

/-- The graph of a definable continuous scalar function over a definably
connected set is definably connected. -/
theorem isDefinablyConnected_section {A : Set (Fin n → K)}
    (hA : IsDefinablyConnected A) (s : (Fin n → K) → K) (hs : ContinuousOn s A)
    (S : PolynomiallyDefinableSet K (n + 1))
    (hS : ∀ x ∈ A, ∀ t, Fin.cons t x ∈ S.points ↔ t = s x) :
    IsDefinablyConnected ((fun x => Fin.cons (s x) x) '' A) := by
  let G := (S.pullCoordinates (prependedIndex n (n + 1))).inter (agreesOnBase n)
  apply hA.image_of_definable_graph (T := G)
  · apply boxContinuousOn_of_continuousOn
    exact hs.finCons continuousOn_id
  · intro x hx y
    rw [show G = (S.pullCoordinates (prependedIndex n (n + 1))).inter (agreesOnBase n) from rfl,
      PolynomiallyDefinableSet.mem_inter_iff, mem_pullCoordinates_iff, mem_agreesOnBase]
    have hco : prependVector x (n + 1) y ∘ prependedIndex n (n + 1) = y :=
      funext fun i => prependVector_prependedIndex _ _ _ _
    rw [hco]
    constructor
    · rintro ⟨hy, hx'⟩
      have hy' : y = Fin.cons (y 0) x :=
        funext fun i => Fin.cases rfl (fun j => hx' j) i
      rw [hy', (hS x hx (y 0)).mp (hy' ▸ hy)]
    · intro hy
      subst y
      exact ⟨(hS x hx (s x)).mpr rfl, fun _ => rfl⟩

omit [TopologicalSpace K] [OrderTopology K] in
/-- A region with interval fibers and a connected section is definably
connected. The section meets each vertical interval used to join a
fiber point to it. -/
theorem isDefinablyConnected_of_interval_fibers [IsRealClosed K] (hK : HasQuadraticFactors K)
    {A : Set (Fin n → K)} (s : (Fin n → K) → K)
    (hS : IsDefinablyConnected ((fun x => Fin.cons (s x) x) '' A))
    (B : (Fin n → K) → Set K) (hB : ∀ x ∈ A, (B x).OrdConnected)
    (hs : ∀ x ∈ A, s x ∈ B x) :
    IsDefinablyConnected {y : Fin (n + 1) → K |
      (y ∘ Fin.succ) ∈ A ∧ y 0 ∈ B (y ∘ Fin.succ)} := by
  let T := {y : Fin (n + 1) → K | (y ∘ Fin.succ) ∈ A ∧ y 0 ∈ B (y ∘ Fin.succ)}
  let sectionPoints : Set (Fin (n + 1) → K) := (fun x => Fin.cons (s x) x) '' A
  have hsec : sectionPoints ⊆ T := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx, hs x hx⟩
  refine ⟨hS.1.mono hsec, ?_⟩
  intro U V hU hV hc hd hu hv
  have hconnect (U V : PolynomiallyDefinableSet K (n + 1))
      (hU : BoxOpenWithin T U.points) (hV : BoxOpenWithin T V.points)
      (hcover : T ⊆ U.points ∪ V.points) (hdisj : Disjoint (T ∩ U.points) (T ∩ V.points))
      (hsecU : sectionPoints ⊆ U.points) : T ⊆ U.points := by
    intro y hy
    let x := y ∘ Fin.succ
    let D : Set (Fin (n + 1) → K) := (fun v : Fin 1 → K => Fin.cons (v 0) x) ''
      {v | v 0 ∈ uIcc (s x) (y 0)}
    have hD : IsDefinablyConnected D := isDefinablyConnected_verticalInterval hK x
      (a := min (s x) (y 0)) (b := max (s x) (y 0)) (min_le_max)
    have hsub : D ⊆ T := by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨hy.1, (hB x hy.1).uIcc_subset (hs x hy.1) hy.2 hv⟩
    have hxD : Fin.cons (s x) x ∈ D := ⟨fun _ => s x, left_mem_uIcc, rfl⟩
    have hyD : y ∈ D := by
      refine ⟨fun _ => y 0, right_mem_uIcc, ?_⟩
      exact funext fun i => Fin.cases rfl (fun _ => rfl) i
    have hdisj' : Disjoint (D ∩ U.points) (D ∩ V.points) :=
      hdisj.mono (inter_subset_inter_left _ hsub) (inter_subset_inter_left _ hsub)
    obtain h | h := hD.subset_or_subset U V (hU.restrict hsub) (hV.restrict hsub)
      (hsub.trans hcover) hdisj'
    · exact h hyD
    · have hz : Fin.cons (s x) x ∈ U.points := hsecU ⟨x, hy.1, rfl⟩
      exact (Set.disjoint_left.mp hdisj' ⟨hxD, hz⟩ ⟨hxD, h hxD⟩).elim
  have hsdisj : Disjoint (sectionPoints ∩ U.points) (sectionPoints ∩ V.points) :=
    hd.mono (inter_subset_inter_left _ hsec) (inter_subset_inter_left _ hsec)
  obtain h | h := hS.subset_or_subset U V (hU.restrict hsec) (hV.restrict hsec)
    (hsec.trans hc) hsdisj
  · obtain ⟨y, hy, hV'⟩ := hv
    exact Set.disjoint_left.mp hd ⟨hy, hconnect U V hU hV hc hd h hy⟩ ⟨hy, hV'⟩
  · obtain ⟨y, hy, hU'⟩ := hu
    rw [union_comm] at hc
    exact Set.disjoint_left.mp hd ⟨hy, hU'⟩ ⟨hy, hconnect V U hV hU hc hd.symm h hy⟩

end RealAlgebraicSets
