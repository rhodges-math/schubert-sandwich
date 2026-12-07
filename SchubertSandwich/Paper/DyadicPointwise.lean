import SchubertSandwich.Paper.DyadicBranchEligibility
import SchubertSandwich.Paper.CoefficientCap
import SchubertSandwich.CompactIncidence.GenericCountTargets
import SchubertSandwich.CubeCovers.RootCounts
import SchubertSandwich.CubeCovers.FiniteEvents

/-! # The witness inequalities for every admissible dyadic mesh -/

namespace Sandwich

open Set Metric CompactIncidence Schubert.FinPermutation CubeCovers

/-- Each candidate witness at the mesh consists of a cube and a coefficient slot. -/
abbrev DyadicCoverWitness (n p : ℕ) := CubeIndex n p × Fin (coefficientCap n)

/-- On a good cube the strict core is contained directly in its closed inverse box. -/
theorem dyadicCubeInner_subset_outer_of_good {n p : ℕ}
    (data : RationalAffineData (coordinateDimension n)) (hgood : dyadicCubeGood p data) :
    dyadicCubeInner p data ⊆ dyadicCubeOuter p data := by
  classical
  have he : 0 ≤ dyadicCubeError n p := by unfold dyadicCubeError; positivity
  intro t ht
  rw [dyadicCubeInner, dite_eq_left hgood.1] at ht
  rw [dyadicCubeOuter, dite_eq_left hgood]
  exact innerSet_subset_inverseBox he ht

/-- The upper acceptance event for exactly one cube-slot witness. -/
def dyadicUpperEvent {n p : ℕ} (coeffs : CubeIndex n p → RationalAffineData (coordinateDimension n))
    (witness : DyadicCoverWitness n p) : Set (Fin (coordinateDimension n) → ℝ) :=
  {t | cubeRetained (coeffs witness.1) ∧ t ∈ dyadicCubeOuter p (coeffs witness.1) ∧
    (¬dyadicCubeGood p (coeffs witness.1) ∨ witness.2.val = 0)}

/-- The lower event is the upper event with conditioning and strict inner membership. -/
def dyadicLowerEvent {n p : ℕ} (coeffs : CubeIndex n p → RationalAffineData (coordinateDimension n))
    (witness : DyadicCoverWitness n p) : Set (Fin (coordinateDimension n) → ℝ) :=
  {t | t ∈ dyadicUpperEvent coeffs witness ∧ dyadicCubeGood p (coeffs witness.1) ∧
    t ∈ dyadicCubeInner p (coeffs witness.1)}

/-- Both predicates use the same witness, so lower acceptance always implies upper acceptance. -/
theorem dyadicLowerEvent_subset_dyadicUpperEvent {n p : ℕ}
    (coeffs : CubeIndex n p → RationalAffineData (coordinateDimension n))
    (witness : DyadicCoverWitness n p) :
    dyadicLowerEvent coeffs witness ⊆ dyadicUpperEvent coeffs witness :=
  fun _ ht => ht.1

/-- Every inverse-coordinate or slab outer box is closed. -/
theorem isClosed_dyadicCubeOuter {n p : ℕ} (data : RationalAffineData (coordinateDimension n)) :
    IsClosed (dyadicCubeOuter p data) := by
  classical
  rw [dyadicCubeOuter]
  split_ifs
  · exact isClosed_inverseBox _ _ _ _
  · exact isClosed_slabBox _ _ _ _

/-- The upper acceptance event is closed for each fixed common witness. -/
theorem isClosed_dyadicUpperEvent {n p : ℕ}
    (coeffs : CubeIndex n p → RationalAffineData (coordinateDimension n))
    (witness : DyadicCoverWitness n p) : IsClosed (dyadicUpperEvent coeffs witness) := by
  have houter := isClosed_dyadicCubeOuter (p := p) (coeffs witness.1)
  change IsClosed ({_t : Fin (coordinateDimension n) → ℝ |
      cubeRetained (coeffs witness.1)} ∩
    (dyadicCubeOuter p (coeffs witness.1) ∩
      {_t : Fin (coordinateDimension n) → ℝ |
        ¬dyadicCubeGood p (coeffs witness.1) ∨ witness.2.val = 0}))
  exact isClosed_const.inter (houter.inter isClosed_const)

/-- Every affine core is open, including the empty core of a singular cube. -/
theorem isOpen_dyadicCubeInner {n p : ℕ} (data : RationalAffineData (coordinateDimension n)) :
    IsOpen (dyadicCubeInner p data) := by
  rw [dyadicCubeInner]
  split_ifs
  · exact isOpen_innerSet _ _ _ _
  · exact isOpen_empty

/-- The finite upper witness set at a fixed real target. -/
noncomputable def dyadicUpperWitnesses {n p : ℕ}
    (coeffs : CubeIndex n p → RationalAffineData (coordinateDimension n))
    (t : Fin (coordinateDimension n) → ℝ) : Finset (DyadicCoverWitness n p) := by
  classical
  exact Finset.univ.filter fun witness => t ∈ dyadicUpperEvent coeffs witness

/-- The finite lower witness set at the same target, with the same witness type. -/
noncomputable def dyadicLowerWitnesses {n p : ℕ}
    (coeffs : CubeIndex n p → RationalAffineData (coordinateDimension n))
    (t : Fin (coordinateDimension n) → ℝ) : Finset (DyadicCoverWitness n p) := by
  classical
  exact Finset.univ.filter fun witness => t ∈ dyadicLowerEvent coeffs witness

/-- Membership of an upper witness is exactly its event test. -/
@[simp] theorem mem_dyadicUpperWitnesses {n p : ℕ}
    (coeffs : CubeIndex n p → RationalAffineData (coordinateDimension n))
    (t : Fin (coordinateDimension n) → ℝ) (witness : DyadicCoverWitness n p) :
    witness ∈ dyadicUpperWitnesses coeffs t ↔ t ∈ dyadicUpperEvent coeffs witness := by
  classical
  simp only [dyadicUpperWitnesses, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership of a lower witness is exactly its event test. -/
@[simp] theorem mem_dyadicLowerWitnesses {n p : ℕ}
    (coeffs : CubeIndex n p → RationalAffineData (coordinateDimension n))
    (t : Fin (coordinateDimension n) → ℝ) (witness : DyadicCoverWitness n p) :
    witness ∈ dyadicLowerWitnesses coeffs t ↔ t ∈ dyadicLowerEvent coeffs witness := by
  classical
  simp only [dyadicLowerWitnesses, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The exact lower and upper memberships and their inclusion at any dyadic mesh. -/
theorem dyadicWitnessPredicates_spec (n p : ℕ)
    (coeffs : CubeIndex n p → RationalAffineData (coordinateDimension n))
    (w : DyadicCoverWitness n p) (t : Fin (coordinateDimension n) → ℝ) :
    let data := coeffs w.1
    (w ∈ dyadicLowerWitnesses coeffs t ↔ w.2.val = 0 ∧ cubeRetained data ∧
      dyadicCubeGood p data ∧ t ∈ dyadicCubeInner p data) ∧
    (w ∈ dyadicUpperWitnesses coeffs t ↔ cubeRetained data ∧ t ∈ dyadicCubeOuter p data ∧
      (w.2.val = 0 ∨ ¬dyadicCubeGood p data)) ∧
    dyadicLowerWitnesses coeffs t ⊆ dyadicUpperWitnesses coeffs t := by
  dsimp only
  rw [mem_dyadicLowerWitnesses, mem_dyadicUpperWitnesses]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have hslot := h.1.2.2.resolve_left (not_not_intro h.2.1)
      exact ⟨hslot, h.1.1, h.2.1, h.2.2⟩
    · rintro ⟨hslot, hret, hgood, hin⟩
      exact ⟨⟨hret, dyadicCubeInner_subset_outer_of_good _ hgood hin, Or.inr hslot⟩, hgood, hin⟩
  · exact and_congr_right fun _ => and_congr_right fun _ => or_comm
  · intro witness h
    exact (mem_dyadicUpperWitnesses coeffs t witness).mpr
      (dyadicLowerEvent_subset_dyadicUpperEvent coeffs witness
        ((mem_dyadicLowerWitnesses coeffs t witness).mp h))

/-- On a retained good cube with slot zero the lower event equals the open affine core. -/
theorem dyadicLowerEvent_eq_core {n p : ℕ}
    (coeffs : CubeIndex n p → RationalAffineData (coordinateDimension n))
    (witness : DyadicCoverWitness n p) (hgood : dyadicCubeGood p (coeffs witness.1))
    (hretained : cubeRetained (coeffs witness.1)) (hslot : witness.2.val = 0) :
    dyadicLowerEvent coeffs witness = dyadicCubeInner p (coeffs witness.1) := by
  ext t
  constructor
  · intro ht
    exact ht.2.2
  · intro ht
    have houter := dyadicCubeInner_subset_outer_of_good (coeffs witness.1) hgood ht
    exact ⟨⟨hretained, houter, Or.inr hslot⟩, hgood, ht⟩

/-- Every fixed lower witness has an open target acceptance set. -/
theorem isOpen_dyadicLowerEvent {n p : ℕ}
    (coeffs : CubeIndex n p → RationalAffineData (coordinateDimension n))
    (witness : DyadicCoverWitness n p) : IsOpen (dyadicLowerEvent coeffs witness) := by
  by_cases h : dyadicCubeGood p (coeffs witness.1) ∧
      cubeRetained (coeffs witness.1) ∧ witness.2.val = 0
  · rw [dyadicLowerEvent_eq_core coeffs witness h.1 h.2.1 h.2.2]
    exact isOpen_dyadicCubeInner _
  · have hempty : dyadicLowerEvent coeffs witness = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr (fun _ ht => h ?_)
      exact ⟨ht.2.1, ht.1.1, ht.1.2.2.resolve_left (not_not_intro ht.2.1)⟩
    rw [hempty]
    exact isOpen_empty

section LowerRoots
variable {n p : ℕ} (hn : 2 ≤ n) (u v w : Equiv.Perm (Fin n))
  (hb : length w = length u + length v) (hm : DyadicMeshAdmissible n p)
  (coeffs : CubeIndex n p → RationalAffineData (coordinateDimension n))
  (hdata : ∀ index, (coeffs index).Approximates
    (schubertCoords u v w hb) (schubertBranchMarker u v w hb)
    (fun i => (dyadicCubeCenter n p index i : ℝ)) (dyadicCubeEvalError p))

include hn hdata hm

/-- An accepted lower witness supplies a genuine root in the strict interior of its own cube. -/
theorem dyadic_lower_witness_active_root {t : Fin (coordinateDimension n) → ℝ}
    (ht : t ∈ targetBox n) (witness : DyadicCoverWitness n p)
    (hw : witness ∈ dyadicLowerWitnesses coeffs t) :
    ∃ x ∈ ball (fun i => (dyadicCubeCenter n p witness.1 i : ℝ)) ((dyadicCubeSide p : ℝ) / 2),
      x ∈ schubertActiveFiber u v w hb t := by
  have hevent := (mem_dyadicLowerWitnesses coeffs t witness).mp hw
  have hgood := hevent.2.1
  obtain ⟨x, hx, hroot, _⟩ := schubert_dyadic_core_unique_root hn u v w hb p
    (fun i => (dyadicCubeCenter n p witness.1 i : ℝ)) hm
    (coeffs witness.1) (hdata witness.1) hgood hevent.2.2
  have hxClosed := ball_subset_closedBall hx
  have hmarker := retained_dyadic_outer_active hn hm u v w hb
    (fun i => (dyadicCubeCenter n p witness.1 i : ℝ)) (coeffs witness.1)
    (hdata witness.1) hevent.1.1 ht hevent.1.2.1 x hxClosed
  exact ⟨x, hx, dyadic_closedBall_subset_unitCube n p witness.1 hxClosed, hroot, hmarker⟩

/-- At every finite active fiber the lower witness count is bounded by its cardinality. -/
theorem dyadicLowerWitnesses_card_le_activeFiber {t : Fin (coordinateDimension n) → ℝ}
    (ht : t ∈ targetBox n) (hfinite : (schubertActiveFiber u v w hb t).Finite) :
    (dyadicLowerWitnesses coeffs t).card ≤ Nat.card (schubertActiveFiber u v w hb t) := by
  classical
  have hcount : (dyadicLowerWitnesses coeffs t).card ≤ hfinite.toFinset.card := by
    apply card_le_of_disjoint_roots (dyadicLowerWitnesses coeffs t) hfinite.toFinset
      (fun witness => ball (fun i => (dyadicCubeCenter n p witness.1 i : ℝ))
        ((dyadicCubeSide p : ℝ) / 2))
    · intro a ha b hbw hne
      apply dyadic_balls_disjoint n p
      intro hcube
      have hae := (mem_dyadicLowerWitnesses coeffs t a).mp ha
      have hbe := (mem_dyadicLowerWitnesses coeffs t b).mp hbw
      have haslot := hae.1.2.2.resolve_left (fun hbad => hbad hae.2.1)
      have hbslot := hbe.1.2.2.resolve_left (fun hbad => hbad hbe.2.1)
      exact hne (Prod.ext hcube (Fin.ext (haslot.trans hbslot.symm)))
    · intro witness hw
      obtain ⟨x, hx, hactive⟩ :=
        dyadic_lower_witness_active_root hn u v w hb hm coeffs hdata ht witness hw
      exact ⟨x, hx, hfinite.mem_toFinset.mpr hactive⟩
  exact hcount.trans_eq (Set.ncard_eq_toFinset_card _ hfinite).symm

end LowerRoots

section UpperRoots
variable {n p : ℕ} (hn : 2 ≤ n) (u v w : Equiv.Perm (Fin n))
  (hb : length w = length u + length v) (hm : DyadicMeshAdmissible n p)
  (coeffs : CubeIndex n p → RationalAffineData (coordinateDimension n))
  (hdata : ∀ index, (coeffs index).Approximates
    (schubertCoords u v w hb) (schubertBranchMarker u v w hb)
    (fun i => (dyadicCubeCenter n p index i : ℝ)) (dyadicCubeEvalError p))

include hn hdata hm

/-- Every finite capped active fiber injects into the accepted upper witness set. -/
theorem activeFiber_card_le_dyadicUpperWitnesses {t : Fin (coordinateDimension n) → ℝ}
    (hfinite : (schubertActiveFiber u v w hb t).Finite)
    (hcap : Nat.card (schubertActiveFiber u v w hb t) ≤ coefficientCap n) :
    Nat.card (schubertActiveFiber u v w hb t) ≤ (dyadicUpperWitnesses coeffs t).card := by
  classical
  let : Fintype (schubertActiveFiber u v w hb t) := hfinite.fintype
  choose cube hcube using fun a : schubertActiveFiber u v w hb t =>
    exists_dyadic_closedBall n p a.property.1
  have hcapacity : Fintype.card (schubertActiveFiber u v w hb t) ≤ coefficientCap n := by
    simpa only [Nat.card_eq_fintype_card] using hcap
  have hcount := card_le_upper_of_slots (dyadicUpperWitnesses coeffs t) cube
    (fun index => dyadicCubeGood p (coeffs index)) hcapacity
    (by
      intro a b hgood heq
      apply Subtype.ext
      have hbCube : b.val ∈ closedBall (fun i => (dyadicCubeCenter n p (cube a) i : ℝ))
          ((dyadicCubeSide p : ℝ) / 2) := by simpa only [heq] using hcube b
      exact schubert_good_dyadicCube_injOn u v w hb p
        (fun i => (dyadicCubeCenter n p (cube a) i : ℝ)) (coeffs (cube a))
        (hdata (cube a)) hgood (hcube a) hbCube (a.property.2.1.trans b.property.2.1.symm))
    (by
      intro a j hslot
      apply (mem_dyadicUpperWitnesses coeffs t (cube a, j)).mpr
      have hretained := retained_of_small_marker_dyadic hn u v w hb p
        (fun i => (dyadicCubeCenter n p (cube a) i : ℝ)) hm (coeffs (cube a))
        (hdata (cube a)) (hcube a) a.property.2.2
      have houter : t ∈ dyadicCubeOuter p (coeffs (cube a)) := by
        simpa only [a.property.2.1] using
          schubert_image_mem_dyadicCubeOuter hn u v w hb p
            (fun i => (dyadicCubeCenter n p (cube a) i : ℝ)) hm (coeffs (cube a))
            (hdata (cube a)) (hcube a)
      refine ⟨hretained, houter, ?_⟩
      by_cases hgood : dyadicCubeGood p (coeffs (cube a))
      · exact Or.inr (hslot hgood)
      · exact Or.inl hgood)
  simpa only [Nat.card_eq_fintype_card] using hcount

end UpperRoots

/-- Every target in B has lower and upper common-witness counts bounding the coefficient. -/
theorem dyadicPointwise (n : ℕ) (hn : 2 ≤ n) (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v) (p : ℕ) (hm : DyadicMeshAdmissible n p)
    (coeffs : CubeIndex n p → RationalAffineData (coordinateDimension n))
    (hdata : ∀ index, (coeffs index).Approximates
      (schubertCoords u v w hb) (schubertBranchMarker u v w hb)
      (fun i => (dyadicCubeCenter n p index i : ℝ)) (dyadicCubeEvalError p))
    (t : Fin (coordinateDimension n) → ℝ) (ht : t ∈ targetBox n) :
    (dyadicLowerWitnesses coeffs t).card ≤ SchubertIntersections.schubertCoefficient u v w ∧
      SchubertIntersections.schubertCoefficient u v w ≤ (dyadicUpperWitnesses coeffs t).card := by
  have hgeneric : ∀ y ∈ schubertCountTargets u v w hb,
      eventCount (dyadicLowerEvent coeffs) Finset.univ y ≤
          SchubertIntersections.schubertCoefficient u v w ∧
        SchubertIntersections.schubertCoefficient u v w ≤
          eventCount (dyadicUpperEvent coeffs) Finset.univ y := by
    intro y hy
    obtain ⟨hy, hfinite, hcount, _hregular⟩ := hy
    have hcap : Nat.card (schubertActiveFiber u v w hb y) ≤ coefficientCap n := by
      rw [hcount]
      exact coefficient_cap n hn u v w hb
    have hL := dyadicLowerWitnesses_card_le_activeFiber hn u v w hb hm coeffs hdata hy hfinite
    have hU := activeFiber_card_le_dyadicUpperWitnesses hn u v w hb hm coeffs hdata hfinite hcap
    rw [hcount] at hL hU
    simpa only [eventCount_eq_card, dyadicLowerWitnesses, dyadicUpperWitnesses] using
      And.intro hL hU
  have hall := eventCount_bounds_on_closure
    (fun witness _ => isOpen_dyadicLowerEvent coeffs witness)
    (fun witness _ => isClosed_dyadicUpperEvent coeffs witness) hgeneric t
    (targetBox_subset_countTargets_closure u v w hb hn ht)
  simpa only [eventCount_eq_card, dyadicLowerWitnesses, dyadicUpperWitnesses] using hall

end Sandwich
