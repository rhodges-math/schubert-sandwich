import SchubertSandwich.Permanents.DoubledTargetGrouping
import SchubertSandwich.Permanents.ExactlyOneLastIndegree
import SchubertSandwich.Permanents.ExactlyOneInternalLevels

/-! # Exact weights of constraint multigraph orientations

Fix the exterior incidence directions. At a variable pair, the first
endpoint determines the forward count on its doubled path. The last endpoint
checks this count against the incoming cyclic link. The labelled paths then
contribute independent binomial weights.
-/

noncomputable section

namespace Permanents.ClauseSystem

open scoped Classical BigOperators

variable {v c o : ℕ} (system : ClauseSystem v c o)

/-- When no variable is unused, each rank-labelled pair has one literal occurrence. -/
def occurrencePairEquiv [IsEmpty system.UnusedVariable] : Fin o ≃ system.VariablePair :=
  (Equiv.sumEmpty (Fin o) system.UnusedVariable).symm.trans system.variablePairIncidenceEquiv

/-- The occurrence equivalence selects the pair at that literal's variable rank. -/
theorem occurrencePairEquiv_apply [IsEmpty system.UnusedVariable] (j : Fin o) :
    system.occurrencePairEquiv j = system.occurrencePair j := rfl

private abbrev ExteriorEdge :=
  system.VariablePair ⊕ ((Fin o × Bool) ⊕ (system.UnusedVariable × Bool))

private def exteriorEquiv [IsEmpty system.UnusedVariable] :
    (ExteriorEdge system → Bool) ≃ ((Fin o × Bool → Bool) × (system.VariablePair → Bool)) where
  toFun d := (fun p => d (.inr (.inl p)), fun x => d (.inl x))
  invFun cd
    | .inl x => cd.2 x
    | .inr (.inl p) => cd.1 p
    | .inr (.inr p) => isEmptyElim p.1
  left_inv d := by
    funext e
    rcases e with x | p | ⟨e, _⟩
    · rfl
    · rfl
    · exact isEmptyElim e
  right_inv _ := rfl

/-- The incoming literal incidences meet the two targets at each constraint. -/
def ConstraintPortTargets (ports : Fin o × Bool → Bool) : Prop :=
  ∀ i side, (∑ j : Fin o, if system.clause j = i then
    (ports (j, if system.sign j then side else !side)).toNat else 0) =
      if side then fibreCount system.clause i - 1 else 1

private def requiredCount [IsEmpty system.UnusedVariable] (ports : Fin o × Bool → Bool)
    (cyclic : system.VariablePair → Bool) (p : system.VariablePair) : Fin 3 :=
  ⟨(!cyclic p).toNat + (!(ports (system.occurrencePairEquiv.symm p, false))).toNat, by
    have h₁ : (!cyclic p).toNat ≤ 1 := by cases cyclic p <;> decide
    have h₂ : (!(ports (system.occurrencePairEquiv.symm p, false))).toNat ≤ 1 := by
      cases ports (system.occurrencePairEquiv.symm p, false) <;> decide
    omega⟩

private def lastTarget [IsEmpty system.UnusedVariable] (ports : Fin o × Bool → Bool)
    (cyclic : system.VariablePair → Bool) (count : Fin 3) (p : system.VariablePair) : Prop :=
  count.val + (cyclic (system.previousVariablePair p)).toNat +
    (!(ports (system.occurrencePairEquiv.symm p, true))).toNat = 2

/-- The path multiplicity after fixing the two exterior incidences and the cyclic links. -/
def pairPortWeight [IsEmpty system.UnusedVariable] (s : ℕ) (ports : Fin o × Bool → Bool)
    (cyclic : system.VariablePair → Bool) (p : system.VariablePair) : ℕ :=
  let count := requiredCount system ports cyclic p
  if lastTarget system ports cyclic count p then (Nat.choose 2 count.val) ^ s else 0

/-- The path weight uses the two outside incidences and the previous cyclic link. -/
theorem pairPortWeight_eq [IsEmpty system.UnusedVariable] (s : ℕ) (ports : Fin o × Bool → Bool)
    (cyclic : system.VariablePair → Bool) (p : system.VariablePair) :
    system.pairPortWeight s ports cyclic p =
      let j := system.occurrencePairEquiv.symm p
      let count := (!cyclic p).toNat + (!ports (j, false)).toNat
      if count + (cyclic (system.previousVariablePair p)).toNat + (!ports (j, true)).toNat = 2
        then (Nat.choose 2 count) ^ s else 0 := by
  dsimp only [pairPortWeight, lastTarget, requiredCount]
  split_ifs with h
  · exact ite_eq_left h
  · exact ite_eq_right h

private theorem forward_bits (b : Fin 3) :
    (forwardPairRepresentative b).val.1.toNat + (forwardPairRepresentative b).val.2.toNat =
      b.val :=
  (forwardPairRepresentative b).property

private theorem backward_bits (b : Fin 3) :
    (!(forwardPairRepresentative b).val.1).toNat + (!(forwardPairRepresentative b).val.2).toNat =
      2 - b.val := by
  fin_cases b <;> decide

private theorem profile_iff [IsEmpty system.UnusedVariable] (s : ℕ) (hs : 0 < s)
    (ports : Fin o × Bool → Bool) (cyclic : system.VariablePair → Bool)
    (counts : system.VariablePair → Fin 3) :
    DoubledProfileTarget s (system.orientationEndpoints s) (system.orientationTargets s)
      counts ((exteriorEquiv system).symm (ports, cyclic)) ↔
      counts = requiredCount system ports cyclic ∧ system.ConstraintPortTargets ports ∧
      ∀ p, lastTarget system ports cyclic (counts p) p := by
  let outside := (exteriorEquiv system).symm (ports, cyclic)
  let dir := doubledPathRepresentative s counts outside
  have hcycle (p : system.VariablePair) : dir (.inr (.inl p)) = cyclic p := rfl
  have hocc (j : Fin o) (side : Bool) :
      dir (.inr (.inr (.inl (j, side)))) = ports (j, side) := rfl
  have hport (p : system.VariablePair) (side : Bool) :
      dir (system.pairIncidenceEdge s p side) =
        ports (system.occurrencePairEquiv.symm p, side) := by
    obtain ⟨j, rfl⟩ := system.occurrencePairEquiv.surjective p
    rw [Equiv.symm_apply_apply, occurrencePairEquiv_apply, pairIncidenceEdge_occurrence]
    exact hocc j side
  have hbits (p : system.VariablePair) (segment : Fin s) :
      dir (.inl ((p, segment), false)) = (forwardPairRepresentative (counts p)).val.1 ∧
      dir (.inl ((p, segment), true)) = (forwardPairRepresentative (counts p)).val.2 :=
    ⟨rfl, rfl⟩
  have ha (p : system.VariablePair) :
      orientationIndegree (system.orientationEndpoints s) dir (.inr (.inl (p, false))) =
        system.orientationTargets s (.inr (.inl (p, false))) ↔
        counts p = requiredCount system ports cyclic p := by
    rw [orientationIndegree_first system s hs dir, (hbits p _).1, (hbits p _).2,
      backward_bits, hcycle, hport, Fin.ext_iff]
    change 2 - (counts p).val + (!cyclic p).toNat +
      (!(ports (system.occurrencePairEquiv.symm p, false))).toNat = 2 ↔
      (counts p).val = (!cyclic p).toNat +
        (!(ports (system.occurrencePairEquiv.symm p, false))).toNat
    have hb := (counts p).isLt
    omega
  have hb (p : system.VariablePair) :
      orientationIndegree (system.orientationEndpoints s) dir (.inr (.inl (p, true))) =
        system.orientationTargets s (.inr (.inl (p, true))) ↔
        lastTarget system ports cyclic (counts p) p := by
    rw [orientationIndegree_last system s hs dir, (hbits p _).1, (hbits p _).2,
      forward_bits, hcycle, hport]
    rfl
  have hi (p : system.VariablePair) (k : Fin (s - 1)) :
      orientationIndegree (system.orientationEndpoints s) dir (.inr (.inr (.inl (p, k)))) =
        system.orientationTargets s (.inr (.inr (.inl (p, k)))) := by
    rw [orientationIndegree_internal, (hbits p _).1, (hbits p _).2, (hbits p _).1,
      (hbits p _).2, forward_bits]
    have h := backward_bits (counts p)
    have hl := (counts p).isLt
    change _ = 2
    omega
  have hc (i : Fin c) (side : Bool) :
      orientationIndegree (system.orientationEndpoints s) dir (.inl (i, side)) =
        (∑ j : Fin o, if system.clause j = i then
          (ports (j, if system.sign j then side else !side)).toNat else 0) := by
    simp only [orientationIndegree_constraint, hocc]
  constructor
  · intro h
    exact ⟨funext fun p => (ha p).mp (h _), fun i side => (hc i side).symm.trans (h _),
      fun p => (hb p).mp (h _)⟩
  · rintro ⟨hcounts, hp, hlast⟩ (⟨i, side⟩ | ⟨p, side⟩ | ⟨p, k⟩ | unused)
    · exact (hc i side).trans (hp i side)
    · cases side
      · exact (ha p).mpr (congrFun hcounts p)
      · exact (hb p).mpr (hlast p)
    · exact hi p k
    · exact isEmptyElim unused

private abbrev profileFintype : Fintype (system.VariablePair → Fin 3) :=
  @Pi.instFintype system.VariablePair (fun _ => Fin 3) (fun _ _ => Classical.propDecidable _)
    inferInstance inferInstance

private theorem sum_profiles [IsEmpty system.UnusedVariable] (s : ℕ) (hs : 0 < s)
    (ports : Fin o × Bool → Bool) (cyclic : system.VariablePair → Bool) :
    letI := profileFintype system
    (∑ counts : system.VariablePair → Fin 3, if
      DoubledProfileTarget s (system.orientationEndpoints s) (system.orientationTargets s)
        counts ((exteriorEquiv system).symm (ports, cyclic))
      then pathPatternMultiplicity s counts else 0) =
      if system.ConstraintPortTargets ports then ∏ p, system.pairPortWeight s ports cyclic p
      else 0 := by
  let _ := profileFintype system
  let counts₀ := requiredCount system ports cyclic
  have h (counts : system.VariablePair → Fin 3) :
      DoubledProfileTarget s (system.orientationEndpoints s) (system.orientationTargets s)
        counts ((exteriorEquiv system).symm (ports, cyclic)) ↔
        counts = counts₀ ∧ system.ConstraintPortTargets ports ∧
          ∀ p, lastTarget system ports cyclic (counts₀ p) p := by
    rw [profile_iff system s hs ports cyclic]
    exact and_congr_right fun h => by rw [h]
  rw [Finset.sum_eq_single counts₀]
  · by_cases hp : system.ConstraintPortTargets ports
    · rw [ite_eq_left hp]
      by_cases hl : ∀ p, lastTarget system ports cyclic (counts₀ p) p
      · rw [ite_eq_left ((h counts₀).mpr ⟨rfl, hp, hl⟩), pathPatternMultiplicity]
        apply Finset.prod_congr rfl
        intro p _
        exact (ite_eq_left (hl p)).symm
      · rw [ite_eq_right (fun ha => hl ((h counts₀).mp ha).2.2)]
        obtain ⟨p, hbad⟩ := not_forall.mp hl
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ p)
        exact ite_eq_right hbad
    · rw [ite_eq_right hp, ite_eq_right (fun ha => hp ((h counts₀).mp ha).2.1)]
  · intro counts _ hne
    exact ite_eq_right (fun ha => hne ((h counts).mp ha).1)
  · exact fun h => (h (Finset.mem_univ counts₀)).elim

/-- Sum only over the constraint and cyclic directions, counting every labelled path exactly. -/
theorem exactOrientationCount_eq_weighted_ports [IsEmpty system.UnusedVariable] (s : ℕ)
    (hs : 0 < s) :
    Nat.card (system.ExactOrientation s) =
      ∑ ports : Fin o × Bool → Bool, if system.ConstraintPortTargets ports then
        ∑ cyclic : system.VariablePair → Bool, ∏ p, system.pairPortWeight s ports cyclic p
        else 0 := by
  let _ := profileFintype system
  let E := exteriorEquiv system
  let allowed := DoubledProfileTarget s
    (system.orientationEndpoints s) (system.orientationTargets s)
  let weight := pathPatternMultiplicity (P := system.VariablePair) s
  have hgroup := targetDoubledPathGroupingEquiv s hs (system.orientationEndpoints s)
    (system.orientationTargets s) (fun _ _ => rfl)
    (fun d => ExactOrientation.uniformPathCounts system s hs d)
  rw [← Nat.card_congr hgroup, card_doubledPathData_filter]
  change (∑ counts, weight counts * Nat.card {d : ExteriorEdge system → Bool //
    allowed counts d}) = _
  have hd (counts : system.VariablePair → Fin 3) :
      weight counts * Nat.card {d : ExteriorEdge system → Bool // allowed counts d} =
        ∑ outside : ExteriorEdge system → Bool, if allowed counts outside then weight counts
          else 0 := by
    have hc : (∑ d : ExteriorEdge system → Bool, if allowed counts d then (1 : ℕ) else 0) =
        Nat.card {d : ExteriorEdge system → Bool // allowed counts d} := by
      rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl
    rw [← hc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro outside _
    by_cases h : allowed counts outside <;> simp [h]
  simp_rw [hd]
  rw [Finset.sum_comm]
  calc
    _ = ∑ pair : (Fin o × Bool → Bool) × (system.VariablePair → Bool),
        ∑ counts, if allowed counts (E.symm pair) then weight counts else 0 :=
      Fintype.sum_equiv E _ _ (fun a => by rw [Equiv.symm_apply_apply])
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro ports _
      by_cases h : system.ConstraintPortTargets ports
      · rw [ite_eq_left h]
        apply Finset.sum_congr rfl
        intro cyclic _
        exact (sum_profiles system s hs ports cyclic).trans (ite_eq_left h)
      · rw [ite_eq_right h]
        apply Finset.sum_eq_zero
        intro cyclic _
        exact (sum_profiles system s hs ports cyclic).trans (ite_eq_right h)

end Permanents.ClauseSystem
