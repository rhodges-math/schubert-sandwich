import SchubertSandwich.RealAlgebraicSets.RoadmapProof.Interfaces
import SchubertSandwich.RealAlgebraicSets.RoadmapProof.RecursionGlue

/-! # Recursion of the roadmap: Lemmas 15.8 and 15.9

Basu, Pollack and Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Section 15.2. The roadmap
of a
closed bounded set `V ⊆ ℝ^(k+1)` is the union of the distinguished curves and of roadmaps `Ms v`
of the
slices over the distinguished values `v`. Lemma 15.8: its trace on a component of the slab around
one
distinguished value is connected. Lemma 15.9: its trace on a component of `V` is connected.
-/

namespace RealAlgebraicSets.RoadmapProof

open Set

variable {k : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (k + 1))

/-- The band property of `CurveSegments` (Proposition 15.4). -/
def BandProperty (V : Set E) (H : Finset ℝ) : Prop :=
  ∀ a b c, c ∈ Icc a b → (H : Set ℝ) ∩ Icc a b ⊆ {c} →
    ∀ x ∈ firstBand V a b,
      (connectedComponentIn (firstBand V a b) x ∩ {y | y 0 = c}).Nonempty ∧
      ∀ z ∈ connectedComponentIn (firstBand V a b) x ∩ {y | y 0 = c},
        connectedComponentIn (firstBand V a b) x ∩ {y | y 0 = c} =
          connectedComponentIn (firstFiber V c) z

/-- The roadmap: the curves together with the slice roadmaps over the distinguished values. -/
def roadmapSet {ι : Type*} (Dist : Finset ℝ) (lo hi : ι → ℝ) (path : ι → ℝ → E)
    (Ms : ℝ → Set E) : Set E :=
  (⋃ j, path j '' Icc (lo j) (hi j)) ∪ ⋃ w ∈ Dist, Ms w

/-- Projection to the first Euclidean coordinate is continuous. -/
theorem continuous_coord_zero : Continuous fun y : E => y 0 :=
  PiLp.continuous_apply 2 (fun _ : Fin (k + 1) => ℝ) 0

/-- A closed set restricted to a closed first-coordinate interval is closed. -/
theorem isClosed_firstBand {V : Set E} (hV : IsClosed V) (a b : ℝ) :
    IsClosed (firstBand V a b) :=
  hV.inter (isClosed_Icc.preimage continuous_coord_zero)

/-- The half of a slab below or above `v`. -/
def slabSide (a v b : ℝ) (up : Bool) : Set ℝ := bif up then Icc v b else Icc a v

/-- Lemma 15.8: the roadmap meets a component of the slab around `v` in a nonempty preconnected
set. -/
theorem slab_trace {V : Set E} {Dist H : Finset ℝ} (hHD : H ⊆ Dist) {a b v : ℝ} (hv : v ∈ Dist)
    (hav : a ≤ v) (hvb : v ≤ b) (hcell : ∀ w ∈ Dist, w ∈ Icc a b → w = v)
    {ι : Type*} (lo hi : ι → ℝ) (path : ι → ℝ → E)
    (hcont : ∀ j, ContinuousOn (path j) (Icc (lo j) (hi j)))
    (hfirst : ∀ j, ∀ t ∈ Icc (lo j) (hi j), path j t 0 = t)
    (hin : ∀ j, path j '' Icc (lo j) (hi j) ⊆ V)
    (hlo : ∀ j, lo j ∈ Dist) (hhi : ∀ j, hi j ∈ Dist)
    (hband : BandProperty V H) (Ms : ℝ → Set E) (hMs : ∀ w, Ms w ⊆ {y | y 0 = w})
    (hMsconn : ∀ z ∈ firstFiber V v, IsConnected (connectedComponentIn (firstFiber V v) z ∩ Ms v))
    (hpath : ∀ j, v ∈ Icc (lo j) (hi j) → path j v ∈ Ms v)
    {y : E} (hy : y ∈ firstBand V a b) :
    IsPreconnected (connectedComponentIn (firstBand V a b) y ∩ roadmapSet Dist lo hi path Ms) ∧
      (connectedComponentIn (firstBand V a b) y ∩ roadmapSet Dist lo hi path Ms).Nonempty := by
  set Ec := connectedComponentIn (firstBand V a b) y with hEc
  have hHab : (H : Set ℝ) ∩ Icc a b ⊆ {v} := fun w hw => hcell w (hHD hw.1) hw.2
  obtain ⟨⟨z, hzE, hz0⟩, hF⟩ := hband a b v ⟨hav, hvb⟩ hHab y hy
  have hFz := hF z ⟨hzE, hz0⟩
  have hzV : z ∈ firstFiber V v := ⟨(connectedComponentIn_subset _ _ hzE).1, hz0⟩
  have hK : Ec ∩ Ms v = connectedComponentIn (firstFiber V v) z ∩ Ms v := by
    rw [← hFz]
    ext w
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, hMs v h2⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
  have hKc : IsConnected (Ec ∩ Ms v) := hK ▸ hMsconn z hzV
  let P : ι × Bool → Set E := fun q => path q.1 '' (Icc (lo q.1) (hi q.1) ∩ slabSide a v b q.2)
  have hside : ∀ up, slabSide a v b up ⊆ Icc a b := by
    intro up t ht
    cases up
    · exact ⟨ht.1, ht.2.trans hvb⟩
    · exact ⟨hav.trans ht.1, ht.2⟩
  have hPband : ∀ q, P q ⊆ firstBand V a b := by
    rintro q _ ⟨t, ⟨ht, hts⟩, rfl⟩
    refine ⟨hin q.1 ⟨t, ht, rfl⟩, ?_⟩
    change path q.1 t 0 ∈ Icc a b
    rw [hfirst q.1 t ht]
    exact hside q.2 hts
  have hPpre : ∀ q, IsPreconnected (P q) := by
    intro q
    have : (Icc (lo q.1) (hi q.1) ∩ slabSide a v b q.2).OrdConnected := by
      rcases q with ⟨j, _ | _⟩ <;>
        simp only [slabSide, Bool.cond_false, Bool.cond_true] <;> infer_instance
    exact this.isPreconnected.image _ ((hcont q.1).mono inter_subset_left)
  have hPv : ∀ q, (P q).Nonempty → v ∈ Icc (lo q.1) (hi q.1) ∧ path q.1 v ∈ P q := by
    rintro q ⟨_, ⟨t, ⟨ht, hts⟩, rfl⟩⟩
    have hv' : v ∈ Icc (lo q.1) (hi q.1) := by
      cases hq : q.2
      · rw [hq] at hts
        refine ⟨ht.1.trans hts.2, ?_⟩
        by_contra hlt
        push Not at hlt
        exact hlt.ne (hcell _ (hhi q.1) ⟨hts.1.trans ht.2, hlt.le.trans hvb⟩)
      · rw [hq] at hts
        refine ⟨?_, hts.1.trans ht.2⟩
        by_contra hlt
        push Not at hlt
        exact hlt.ne' (hcell _ (hlo q.1) ⟨hav.trans hlt.le, ht.1.trans hts.2⟩)
    refine ⟨hv', v, ⟨hv', ?_⟩, rfl⟩
    cases q.2
    · exact ⟨hav, le_rfl⟩
    · exact ⟨le_rfl, hvb⟩
  have hQ : ∀ q, Ec ∩ P q = ∅ ∨ (IsPreconnected (Ec ∩ P q) ∧ ((Ec ∩ P q) ∩ (Ec ∩ Ms v)).Nonempty)
    := by
    intro q
    rcases (Ec ∩ P q).eq_empty_or_nonempty with h | h
    · exact Or.inl h
    · right
      have hsub : P q ⊆ Ec :=
        subset_connectedComponentIn_of_meets (hPpre q) (hPband q) (by rwa [inter_comm] at h)
      have heq : Ec ∩ P q = P q := inter_eq_right.2 hsub
      rw [heq]
      obtain ⟨hvI, hvP⟩ := hPv q (heq ▸ h)
      exact ⟨hPpre q, path q.1 v, hvP, hsub hvP, hpath q.1 hvI⟩
  have hset : Ec ∩ roadmapSet Dist lo hi path Ms = (Ec ∩ Ms v) ∪ ⋃ q, Ec ∩ P q := by
    ext w
    simp only [roadmapSet, mem_inter_iff, mem_union, mem_iUnion, mem_image]
    constructor
    · rintro ⟨hwE, (⟨j, t, ht, rfl⟩ | ⟨u, hu, hwu⟩)⟩
      · right
        have htab : t ∈ Icc a b := by
          have := (connectedComponentIn_subset _ _ hwE).2
          rwa [mem_ofPred_eq, hfirst j t ht] at this
        rcases le_total t v with htv | hvt
        · exact ⟨(j, false), hwE, t, ⟨ht, htab.1, htv⟩, rfl⟩
        · exact ⟨(j, true), hwE, t, ⟨ht, hvt, htab.2⟩, rfl⟩
      · have huD : u ∈ Dist := hu
        have hw0 : w 0 = u := hMs u hwu
        have hwab := (connectedComponentIn_subset _ _ hwE).2
        rw [mem_ofPred_eq, hw0] at hwab
        rw [hcell u huD hwab] at hwu
        exact Or.inl ⟨hwE, hwu⟩
    · rintro (⟨hwE, hwM⟩ | ⟨q, hwE, t, ht, rfl⟩)
      · refine ⟨hwE, Or.inr ?_⟩
        exact ⟨v, hv, hwM⟩
      · exact ⟨hwE, Or.inl ⟨q.1, t, ht.1, rfl⟩⟩
  rw [hset]
  exact ⟨isPreconnected_union_iUnion_of_center _ hKc.isPreconnected hKc.nonempty hQ,
    hKc.nonempty.mono subset_union_left⟩

/-- Lemma 15.9: the roadmap meets every component of `V` in a nonempty connected set. The slabs
are the
cells around the distinguished values. Each slab component contains a marked point of `S v` in the
middle slice, so there are finitely many components and they form a finite closed cover. -/
theorem roadmapSet_trace_isConnected {V : Set E} (hV : IsClosed V) {R : ℝ}
    (hR : ∀ y ∈ V, |y 0| < R) {Dist H : Finset ℝ} (hHD : H ⊆ Dist) (hne : Dist.Nonempty)
    (hDR : ∀ v ∈ Dist, |v| < R) {ι : Type*} (lo hi : ι → ℝ) (path : ι → ℝ → E)
    (hcont : ∀ j, ContinuousOn (path j) (Icc (lo j) (hi j)))
    (hfirst : ∀ j, ∀ t ∈ Icc (lo j) (hi j), path j t 0 = t)
    (hin : ∀ j, path j '' Icc (lo j) (hi j) ⊆ V)
    (hlo : ∀ j, lo j ∈ Dist) (hhi : ∀ j, hi j ∈ Dist)
    (hCS1 : ∀ s, s ∉ H → ∀ x ∈ firstFiber V s, ∃ j, s ∈ Icc (lo j) (hi j) ∧
      path j s ∈ connectedComponentIn (firstFiber V s) x)
    (hband : BandProperty V H) (Ms : ℝ → Set E) (hMs : ∀ w, Ms w ⊆ {y | y 0 = w})
    (hMsconn : ∀ v ∈ Dist, ∀ z ∈ firstFiber V v,
      IsConnected (connectedComponentIn (firstFiber V v) z ∩ Ms v))
    (S : ℝ → Finset E)
    (hS : ∀ v ∈ Dist, ∀ z ∈ firstFiber V v, ∃ s ∈ S v, s ∈ connectedComponentIn (firstFiber V v) z)
    (hpath : ∀ j, ∀ v ∈ Dist, v ∈ Icc (lo j) (hi j) → path j v ∈ Ms v)
    {x : E} (hx : x ∈ V) :
    IsConnected (connectedComponentIn V x ∩ roadmapSet Dist lo hi path Ms) := by
  set a := cellLow Dist R
  set b := cellHigh Dist R
  set C := connectedComponentIn V x
  have hab : ∀ v ∈ Dist, a v ≤ v ∧ v ≤ b v := fun v hv =>
    ⟨cellLow_le Dist (abs_lt.1 (hDR v hv)).1, le_cellHigh Dist (abs_lt.1 (hDR v hv)).2⟩
  have hslab : ∀ v ∈ Dist, ∀ y ∈ firstBand V (a v) (b v),
      IsPreconnected (connectedComponentIn (firstBand V (a v) (b v)) y ∩
        roadmapSet Dist lo hi path Ms) ∧
      (connectedComponentIn (firstBand V (a v) (b v)) y ∩ roadmapSet Dist lo hi path Ms).Nonempty :=
    fun v hv y hy => slab_trace hHD hv (hab v hv).1 (hab v hv).2 (fun w hw hwI => eq_of_mem_cell
      hw hwI)
      lo hi path hcont hfirst hin hlo hhi hband Ms hMs (hMsconn v hv) (fun j hj => hpath j v hv
        hj) hy
  have hbandV : ∀ v, firstBand V (a v) (b v) ⊆ V := fun v => inter_subset_left
  have hsubC : ∀ v, ∀ s ∈ firstBand V (a v) (b v), s ∈ C →
      connectedComponentIn (firstBand V (a v) (b v)) s ⊆ C := fun v s hs hsC =>
    subset_connectedComponentIn_of_meets isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans (hbandV v)) ⟨s, mem_connectedComponentIn hs, hsC⟩
  let 𝓔 : Set (Set E) := {e | ∃ v ∈ Dist, ∃ s ∈ S v, s ∈ firstBand V (a v) (b v) ∧ s ∈ C ∧
    e = connectedComponentIn (firstBand V (a v) (b v)) s}
  have hfin : 𝓔.Finite := by
    refine ((Dist.finite_toSet).biUnion fun v _ =>
      ((S v).finite_toSet.image fun s => connectedComponentIn (firstBand V (a v) (b v)) s)).subset
        ?_
    rintro e ⟨v, hv, s, hs, -, -, rfl⟩
    exact mem_biUnion hv ⟨s, hs, rfl⟩
  -- every point of `C` lies in a member of the cover
  have hcover' : ∀ y ∈ C, ∃ v ∈ Dist, y ∈ firstBand V (a v) (b v) ∧
      connectedComponentIn (firstBand V (a v) (b v)) y ∈ 𝓔 := by
    intro y hyC
    have hyV : y ∈ V := connectedComponentIn_subset _ _ hyC
    obtain ⟨v, hv, hyv⟩ := exists_mem_cell hne (hR y hyV)
    have hyB : y ∈ firstBand V (a v) (b v) := ⟨hyV, hyv⟩
    refine ⟨v, hv, hyB, ?_⟩
    have hHab : (H : Set ℝ) ∩ Icc (a v) (b v) ⊆ {v} := fun w hw => eq_of_mem_cell (hHD hw.1) hw.2
    obtain ⟨⟨z, hzE, hz0⟩, hF⟩ := hband (a v) (b v) v (hab v hv) hHab y hyB
    have hzV : z ∈ firstFiber V v := ⟨hbandV v (connectedComponentIn_subset _ _ hzE), hz0⟩
    obtain ⟨s, hsS, hsz⟩ := hS v hv z hzV
    rw [← hF z ⟨hzE, hz0⟩] at hsz
    have hsE := hsz.1
    have hsB : s ∈ firstBand V (a v) (b v) := connectedComponentIn_subset _ _ hsE
    have hsC : s ∈ C := hsubC v y hyB hyC hsE
    exact ⟨v, hv, s, hsS, hsB, hsC, (connectedComponentIn_eq hsE).symm ▸ rfl⟩
  have hpre : IsPreconnected (C ∩ roadmapSet Dist lo hi path Ms) := by
    refine isPreconnected_inter_of_closed_cover isPreconnected_connectedComponentIn 𝓔 hfin ?_ ?_
      ?_ ?_ ?_
    · rintro e ⟨v, -, s, -, -, -, rfl⟩
      exact isClosed_componentIn_of_isClosed (isClosed_firstBand hV _ _) s
    · rintro e ⟨v, -, s, -, hsB, hsC, rfl⟩
      exact hsubC v s hsB hsC
    · intro y hy
      obtain ⟨v, -, hyB, hmem⟩ := hcover' y hy
      exact ⟨_, hmem, mem_connectedComponentIn hyB⟩
    · rintro e ⟨v, hv, s, -, hsB, -, rfl⟩
      exact (hslab v hv s hsB).1
    · rintro e ⟨v, hv, s, -, hsB, -, rfl⟩ e' ⟨w, hw, s', -, hsB', -, rfl⟩ ⟨y, hye, hye'⟩
      by_cases hvw : v = w
      · subst hvw
        rw [connectedComponentIn_eq hye, connectedComponentIn_eq hye', inter_self]
        have hyB : y ∈ firstBand V (a v) (b v) := connectedComponentIn_subset _ _ hye
        exact (hslab v hv y hyB).2
      · have hyBv : y ∈ firstBand V (a v) (b v) := connectedComponentIn_subset _ _ hye
        have hyBw : y ∈ firstBand V (a w) (b w) := connectedComponentIn_subset _ _ hye'
        have hyH : y 0 ∉ H := by
          intro hH
          exact hvw ((eq_of_mem_cell (hHD hH) hyBv.2).symm.trans (eq_of_mem_cell (hHD hH) hyBw.2))
        obtain ⟨j, hjI, hjF⟩ := hCS1 (y 0) hyH y ⟨hyBv.1, rfl⟩
        have hFsub : ∀ u, y ∈ firstBand V (a u) (b u) →
            connectedComponentIn (firstFiber V (y 0)) y ⊆
              connectedComponentIn (firstBand V (a u) (b u)) y := by
          intro u hyu
          refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
            (mem_connectedComponentIn ⟨hyBv.1, rfl⟩) ?_
          intro q hq
          obtain ⟨hqV, hq0⟩ := connectedComponentIn_subset _ _ hq
          refine ⟨hqV, ?_⟩
          change q 0 ∈ Icc (a u) (b u)
          rw [hq0]
          exact hyu.2
        refine ⟨path j (y 0), ⟨?_, ?_⟩, Or.inl (mem_iUnion.2 ⟨j, y 0, hjI, rfl⟩)⟩
        · rw [connectedComponentIn_eq hye]
          exact hFsub v hyBv hjF
        · rw [connectedComponentIn_eq hye']
          exact hFsub w hyBw hjF
  refine ⟨?_, hpre⟩
  obtain ⟨v, hv, hxB, -⟩ := hcover' x (mem_connectedComponentIn hx)
  exact (hslab v hv x hxB).2.mono (inter_subset_inter_left _
    (hsubC v x hxB (mem_connectedComponentIn hx)))

end RealAlgebraicSets.RoadmapProof
