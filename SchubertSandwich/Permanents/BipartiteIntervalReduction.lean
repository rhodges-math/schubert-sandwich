import SchubertSandwich.Permanents.BipartiteAllocationReadback
import SchubertSandwich.Permanents.OrientationAllocationCompile
import SchubertSandwich.Permanents.OrientationNumbering
import SchubertSandwich.Permanents.SignBalancedAddresses

/-! # The interval allocation instances of a bipartite orientation problem -/

namespace Permanents

open Complexity
open scoped Classical BigOperators

/-- Correctness of both interval instances written from the normalized graph. -/
def BipartiteAllocationResult (s : ℕ) (fields : AllocationWireFields) (count : ℕ) : Prop :=
  ∃ (ends : Fin fields.edges → Fin fields.vertices × Fin fields.vertices)
    (target : Fin fields.vertices → ℕ)
    (two : AllocationIntervals (fields.vertices * (2 * s))),
    (∀ site : Fin (fields.vertices * (2 * s)),
      deadlineBlockCapacity fields.vertices s site = 1 ∨
      deadlineBlockCapacity fields.vertices s site = 2) ∧
    (∀ job : Fin (2 * (fields.vertices * (2 * s))),
      (fields.jobLeft job.val, fields.jobRight job.val) =
      ((two.left job).val, (two.right job).val)) ∧
    Nonempty (CapacityAllocation (orientationIntervalAllowed s ends target)
      (deadlineBlockCapacity fields.vertices s) ≃ two.Allocation) ∧
    Nat.ModEq (2 ^ s) (Nat.card (CapacityAllocation (orientationIntervalAllowed s ends target)
      (deadlineBlockCapacity fields.vertices s))) count

private theorem parityPad_eq {l : ℕ} (b : Fin l → ℕ) (data : ℕ → ℕ)
    (hdata : ∀ i : Fin l, data i.val = b i) :
    allocationParityPad l data = (∑ i : Fin l, b i) % 2 := by
  unfold allocationParityPad
  rw [← Fin.sum_univ_eq_sum_range data l]
  simp only [hdata]

private theorem interval_capacity_one_or_two {v s : ℕ} (site : Fin (v * (2 * s))) :
    deadlineBlockCapacity v s site = 1 ∨ deadlineBlockCapacity v s site = 2 := by
  unfold deadlineBlockCapacity deadlineLocalCapacity
  split_ifs <;> simp only [true_or, or_true]

private noncomputable abbrev classicalSumEq (L R : Type*) : DecidableEq (L ⊕ R) :=
  @instDecidableEqSum L R (Classical.decEq L) (Classical.decEq R)

private theorem numberedBounds {L R E V D : Type*} {δ : ℕ}
    [Fintype E] [Fintype D] [DecidableEq V]
    (number : (L ⊕ Fin δ) ⊕ (R ⊕ Fin δ) ≃ V) (label : E ⊕ Fin δ ≃ D)
    (left : E → L) (right : E → R) (bLeft : L → ℕ) (bRight : R → ℕ)
    (hdegree : ∀ vertex : L ⊕ R,
      let b := Sum.elim bLeft bRight vertex
      let d := @orientationDegree _ _ _ (classicalSumEq L R)
        (bipartiteEndpoints left right) vertex
      b ≤ 2 ∧ b ≤ d ∧ d - b ≤ 2) (i : V) :
    let b := signBalancedTarget bLeft bRight (number.symm i)
    let d := orientationDegree (numberedEndpoints number label
      (signBalancedEndpoints left right)) i
    b ≤ 2 ∧ d - b ≤ 2 := by
  dsimp only
  obtain ⟨j, rfl⟩ := number.surjective i
  rw [Equiv.symm_apply_apply, orientationDegree_numbering]
  have h := signBalancedBounds (δ := δ) left right bLeft bRight hdegree j
  exact ⟨h.1, h.2.2⟩

private theorem numberedCount {L R E V D : Type*} {δ : ℕ}
    [Fintype E] [Fintype D] [DecidableEq V]
    (number : (L ⊕ Fin δ) ⊕ (R ⊕ Fin δ) ≃ V) (label : E ⊕ Fin δ ≃ D)
    (left : E → L) (right : E → R) (bLeft : L → ℕ) (bRight : R → ℕ) :
    orientationCount (numberedEndpoints number label (signBalancedEndpoints left right))
        (signBalancedTarget bLeft bRight ∘ number.symm) =
      @orientationCount (L ⊕ R) E _ (classicalSumEq L R)
        (bipartiteEndpoints left right) (Sum.elim bLeft bRight) :=
  (orientationCount_numbering number label _ _).trans
    (signBalancedOrientation_count left right bLeft bRight)

private theorem numberedAllocationResult (fields : AllocationWireFields) {s : ℕ}
    (hsegments : fields.segments = s) (hs : 0 < s) (L : ℕ)
    (ends : Fin fields.edges → Fin fields.vertices × Fin fields.vertices)
    (targets : Fin fields.vertices → ℕ)
    (hleft : ∀ i, fields.first i.val = (ends i).1.val)
    (hright : ∀ i, fields.last i.val = (ends i).2.val)
    (htarget : ∀ i, fields.target i.val = targets i)
    (hcross : ∀ i, (ends i).1.val < L ∧ L ≤ (ends i).2.val)
    (hbound : ∀ i, targets i ≤ 2 ∧ orientationDegree ends i - targets i ≤ 2)
    (hsum : ∑ i, targets i = fields.edges)
    (heven : Even (∑ i : Fin fields.vertices, if i.val < L then targets i else 0)) :
    BipartiteAllocationResult s fields (orientationCount ends targets) := by
  let numbering := orientationTwoJobNumbering hs targets (fun i => (hbound i).1) hsum
  let horder (i : Fin fields.edges) : (ends i).1 < (ends i).2 := by
    change (ends i).1.val < (ends i).2.val
    exact lt_of_lt_of_le (hcross i).1 (hcross i).2
  let two := orientationAllocationIntervals hs ends targets horder numbering
  have hreads := orientationAllocation_compile hs fields hsegments rfl rfl ends targets hleft hright
    htarget L hcross (fun i => (hbound i).1) (fun i => (hbound i).2) hsum heven
  have hcaps := fun i : Fin (fields.vertices * (2 * s)) =>
    interval_capacity_one_or_two (v := fields.vertices) (s := s) i
  have he := forcedJobAllocationEquiv (orientationIntervalAllowed s ends targets)
    (deadlineBlockCapacity fields.vertices s)
    (fun i => deadlineBlockCapacity fields.vertices s i = 1)
  have hcap : (fun i : Fin (fields.vertices * (2 * s)) =>
      deadlineBlockCapacity fields.vertices s i +
        @ite ℕ (deadlineBlockCapacity fields.vertices s i = 1) (Classical.propDecidable _) 1 0) =
      fun _ => 2 := by
    funext i
    rcases hcaps i with hi | hi <;> simp [hi]
  rw [hcap] at he
  refine ⟨ends, targets, two, hcaps, hreads.1,
    ⟨he.trans (orientationIntervalAllocationEquiv hs ends targets horder numbering)⟩, ?_⟩
  exact orientationInterval_congr hs L ends targets hcross
    (fun i => (hbound i).1) (fun i => (hbound i).2) hsum heven

/-- The mixed-capacity and all-capacity-two instances share sites and have bijective allocations.
The optional new edge preserves the orientation count. -/
theorem bipartiteAllocationMath_spec {l r e s : ℕ} (hs : 0 < s)
    (left : Fin e → Fin l) (right : Fin e → Fin r) (bLeft : Fin l → ℕ) (bRight : Fin r → ℕ)
    (hdegree : ∀ vertex : Fin l ⊕ Fin r,
      let b := Sum.elim bLeft bRight vertex
      let d := orientationDegree (bipartiteEndpoints left right) vertex
      b ≤ 2 ∧ b ≤ d ∧ d - b ≤ 2)
    (hbalance : (∑ i, bLeft i) + ∑ i, bRight i = e)
    (a b u v : ℕ → ℕ)
    (ha : ∀ i : Fin e, a i.val = (left i).val)
    (hb : ∀ i : Fin e, b i.val = (right i).val)
    (hu : ∀ i : Fin l, u i.val = bLeft i)
    (hv : ∀ i : Fin r, v i.val = bRight i) :
    let fields := bipartiteAllocationFields s l r e a b u v
    BipartiteAllocationResult s fields
      (orientationCount (bipartiteEndpoints left right) (Sum.elim bLeft bRight)) := by
  let δ := allocationParityPad l u
  let fields := bipartiteAllocationFields s l r e a b u v
  let number := signBalancedVertexNumbering (δ := δ) (Equiv.refl (Fin l)) (Equiv.refl (Fin r))
  let label := signBalancedEdgeNumbering (δ := δ) (Equiv.refl (Fin e))
  let edges := signBalancedEndpoints (δ := δ) left right
  let demand := signBalancedTarget (δ := δ) bLeft bRight
  let ends := numberedEndpoints number label edges
  let targets := demand ∘ number.symm
  have hreads' :
      (∀ i : Fin fields.edges, fields.first i.val = (ends i).1.val) ∧
      (∀ i : Fin fields.edges, fields.last i.val = (ends i).2.val) ∧
      (∀ i : Fin fields.vertices, fields.target i.val = targets i) :=
    bipartiteAllocation_readback s left right bLeft bRight a b u v ha hb hu hv
  obtain ⟨hleft, hright, htarget⟩ := hreads'
  have hL (i : Fin l ⊕ Fin δ) : (number (.inl i)).val < l + δ := by
    rcases i with i | j
    · have hi := i.isLt
      simp only [number, signBalancedAddress_oldLeft, Equiv.refl_apply]
      omega
    · have hj := j.isLt
      simp only [number, signBalancedAddress_newLeft]
      omega
  have hR (i : Fin r ⊕ Fin δ) : l + δ ≤ (number (.inr i)).val := by
    rcases i with i | j <;> simp only [number, signBalancedAddress_oldRight,
      signBalancedAddress_newRight] <;> omega
  have hcross (i : Fin fields.edges) :
      (ends i).1.val < l + δ ∧ l + δ ≤ (ends i).2.val := by
    obtain ⟨j, rfl⟩ := label.surjective i
    rw [show ends (label j) = _ from numberedEndpoints_at number label edges j]
    exact ⟨hL (Sum.map left id j), hR (Sum.map right id j)⟩
  have hdec : classicalSumEq (Fin l) (Fin r) = (inferInstance : DecidableEq (Fin l ⊕ Fin r)) :=
    Subsingleton.elim _ _
  have hdegree' (i : Fin fields.vertices) :
      targets i ≤ 2 ∧ orientationDegree ends i - targets i ≤ 2 := by
    apply numberedBounds number label left right bLeft bRight _ i
    intro vertex
    have hd := congrArg (fun D : DecidableEq (Fin l ⊕ Fin r) =>
      @orientationDegree _ _ _ D (bipartiteEndpoints left right) vertex) hdec
    dsimp only
    rw [hd]
    exact hdegree vertex
  have hsum : ∑ i, targets i = fields.edges := by
    change ∑ i, (demand ∘ number.symm) i = e + δ
    rw [orientationTargetSum_numbering, signBalancedTarget_sum, hbalance]
  have heven : Even (∑ i : Fin fields.vertices, if i.val < l + δ then targets i else 0) := by
    let f := fun i : Fin fields.vertices => if i.val < l + δ then targets i else 0
    change Even (∑ i, f i)
    have h := (Equiv.sum_comp number f).symm
    change (∑ i : Fin fields.vertices, f i) = _ at h
    rw [h, Fintype.sum_sum_type]
    simp only [f, targets, Function.comp_apply, Equiv.symm_apply_apply, hL,
      fun i => not_lt_of_ge (hR i), ite_true, ite_false, demand, signBalancedTarget,
      Sum.elim_inl, Finset.sum_const_zero, Nat.add_zero, Fintype.sum_sum_type, Sum.elim_inr,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rw [Nat.even_iff, show δ = _ from parityPad_eq bLeft u hu]
    omega
  have hd := congrArg (fun D : DecidableEq (Fin l ⊕ Fin r) =>
    @orientationCount _ _ _ D (bipartiteEndpoints left right) (Sum.elim bLeft bRight)) hdec
  have hcount : orientationCount ends targets =
      orientationCount (bipartiteEndpoints left right) (Sum.elim bLeft bRight) :=
    (numberedCount number label left right bLeft bRight).trans hd
  rw [← hcount]
  exact numberedAllocationResult fields rfl hs (l + δ) ends targets hleft hright htarget
    hcross hdegree' hsum heven

/-- The graph and unary precision determine both interval instances in polynomial time. -/
theorem bipartiteIntervalReduction_spec
    {S L R E : List Bool → ℕ} {A B U V : List Bool → ℕ → ℕ}
    (hS : UnaryFn S) (hL : UnaryFn L) (hR : UnaryFn R) (hE : UnaryFn E)
    (hA : UnaryFn fun z => A (pairFst z) (pairSnd z).length)
    (hB : UnaryFn fun z => B (pairFst z) (pairSnd z).length)
    (hU : UnaryFn fun z => U (pairFst z) (pairSnd z).length)
    (hV : UnaryFn fun z => V (pairFst z) (pairSnd z).length) :
    let fields := fun z => bipartiteAllocationFields (S z) (L z) (R z) (E z)
      (A z) (B z) (U z) (V z)
    (fun z => (fields z).mixedCode) ∈ FP ∧ (fun z => (fields z).code) ∈ FP ∧
    ∀ z, 0 < S z →
      ∀ (left : Fin (E z) → Fin (L z)) (right : Fin (E z) → Fin (R z))
        (leftTarget : Fin (L z) → ℕ) (rightTarget : Fin (R z) → ℕ),
        (∀ i, A z i.val = (left i).val) → (∀ i, B z i.val = (right i).val) →
        (∀ i, U z i.val = leftTarget i) → (∀ i, V z i.val = rightTarget i) →
        (∀ vertex : Fin (L z) ⊕ Fin (R z),
          let b := Sum.elim leftTarget rightTarget vertex
          let d := orientationDegree (bipartiteEndpoints left right) vertex
          b ≤ 2 ∧ b ≤ d ∧ d - b ≤ 2) →
        ((∑ i, leftTarget i) + ∑ i, rightTarget i = E z) →
        BipartiteAllocationResult (S z) (fields z)
          (orientationCount (bipartiteEndpoints left right) (Sum.elim leftTarget rightTarget)) := by
  have hd := bipartiteAllocationFields_readable hS hL hR hE hA hB hU hV
  exact ⟨hd.mixedCode_mem_FP, hd.code_mem_FP,
    fun z hs left right targets₁ targets₂ ha hb hu hv hdegree hbalance =>
      bipartiteAllocationMath_spec hs left right targets₁ targets₂ hdegree hbalance
        (A z) (B z) (U z) (V z) ha hb hu hv⟩

end Permanents
