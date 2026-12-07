import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.WriteArithmeticField
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.FixedRegisterProgram

/-! # Installing disjoint arithmetic fields from one shared shape register -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- A field producer has a fixed tape footprint and one advertised output register. -/
structure FieldSetup (n : ℕ) (source : Fin n) where
  /-- The concrete installation machine. -/
  machine : TM n
  /-- Its function on the retained shape. -/
  value : List Bool → List Bool
  /-- The work block and destination this phase may change. -/
  region : Set (Fin n)
  /-- The destination of the new canonical word. -/
  target : Fin n
  /-- The output belongs to this phase's footprint. -/
  target_mem : target ∈ region
  /-- Every phase preserves the original shape. -/
  source_outside : source ∉ region
  /-- Bounds on size and time for this particular field computation. -/
  cost : List Bool → ℕ → Prop
  /-- The exact run and all visited work-head positions. -/
  installs : ∀ (word : List Bool) inputLength capacity (frame : MachineTapes n),
    RegisterFrameReady frame inputLength capacity → frame.work source = registerWord word →
    (∀ i ∈ region, frame.work i = parkedBlank) → cost word capacity →
    ∃ finish, WorkspaceBetween machine frame finish inputLength (4 * capacity + 5) ∧
      RegisterFrameReady finish inputLength capacity ∧ finish.input = frame.input ∧
      finish.work target = registerWord (value word) ∧
      (∀ i ∉ region, finish.work i = frame.work i)

/-- The installation of a short polynomial-time field has a private transform block. -/
noncomputable def shortFieldSetup {n : ℕ} {f : List Bool → List Bool}
    (op : RegisterTransform f) (source target : Fin n)
    (privateSlots : Fin (op.workCount + 2) ↪ Fin n)
    (sourceOut : source ∉ Set.range privateSlots) (targetOut : target ∉ Set.range privateSlots)
    (different : source ≠ target) : FieldSetup n source where
  machine := writeShortFieldTM op source target privateSlots
  value := f
  region := Set.range privateSlots ∪ {target}
  target := target
  target_mem := Or.inr rfl
  source_outside := fun h => h.elim sourceOut different
  cost := fun word capacity => word.length + 1 ≤ capacity ∧
    1 + op.timeBound.eval word.length ≤ capacity
  installs := by
    intro word inputLength capacity frame ready stored blank cost
    obtain ⟨finish, run, settled, input, answer, outside⟩ := writeShortField_between op source
      target privateSlots sourceOut targetOut frame ready word stored
      (fun i => blank _ (Or.inl (Set.mem_range_self i))) (blank target (Or.inr rfl)) cost.1 cost.2
    exact ⟨finish, run, settled, input, answer,
      fun i h => outside i (fun hi => h (Or.inl hi)) (fun same => h (Or.inr same))⟩

/-- A unary clock producer has a short transform block and two expansion registers. -/
noncomputable def clockFieldSetup {n : ℕ} {f : List Bool → List Bool}
    (op : RegisterTransform f) (source : Fin n)
    (privateSlots : Fin (op.workCount + 2) ↪ Fin n) (output : Fin 2 ↪ Fin n)
    (sourceOut : source ∉ Set.range privateSlots) (sourceOutput : source ∉ Set.range output)
    (outputOut : ∀ i, output i ∉ Set.range privateSlots) : FieldSetup n source where
  machine := writeClockFieldTM op source privateSlots output
  value := fun word => List.replicate (Nat.fromBitsLE (f word)) true
  region := Set.range privateSlots ∪ Set.range output
  target := output 1
  target_mem := Or.inr (Set.mem_range_self 1)
  source_outside := fun h => h.elim sourceOut sourceOutput
  cost := fun word capacity => word.length + 1 ≤ capacity ∧
    1 + op.timeBound.eval word.length ≤ capacity ∧
    2 * (Nat.fromBitsLE (f word) + (f word).length + 4) + 2 ≤ capacity
  installs := by
    intro word inputLength capacity frame ready stored blank cost
    obtain ⟨finish, run, settled, input, answer, outside⟩ := writeClockField_between op
      source privateSlots output sourceOut outputOut frame ready word stored
      (fun i => blank _ (Or.inl (Set.mem_range_self i)))
      (fun i => blank _ (Or.inr (Set.mem_range_self i))) cost.1 cost.2.1 cost.2.2
    exact ⟨finish, run, settled, input, answer,
      fun i h => outside i (fun hi => h (Or.inl hi)) (fun hi => h (Or.inr hi))⟩

/-- Install all the fields by a fixed sequence of register operations. -/
def fieldSetupTM {n : ℕ} {source : Fin n} (plan : List (FieldSetup n source)) : TM n :=
  registerProgramTM (plan.map FieldSetup.machine)

/-- Disjoint footprints let every field retain its advertised word and reuse the same bound. -/
theorem fieldSetup_between {n inputLength capacity : ℕ} {source : Fin n}
    (plan : List (FieldSetup n source)) (first : MachineTapes n) (word : List Bool)
    (ready : RegisterFrameReady first inputLength capacity)
    (stored : first.work source = registerWord word)
    (disjoint : plan.Pairwise (fun a b => Disjoint a.region b.region))
    (blank : ∀ a ∈ plan, ∀ i ∈ a.region, first.work i = parkedBlank)
    (budget : ∀ a ∈ plan, a.cost word capacity) :
    ∃ last, WorkspaceBetween (fieldSetupTM plan) first last inputLength (4 * capacity + 5) ∧
      RegisterFrameReady last inputLength capacity ∧ last.input = first.input ∧
      (∀ a ∈ plan, last.work a.target = registerWord (a.value word)) ∧
      (∀ i, (∀ a ∈ plan, i ∉ a.region) → last.work i = first.work i) := by
  induction plan generalizing first with
  | nil =>
    have initial : (first.atState (skipTM (n := n)).qstart).WithinDecisionSpace inputLength
      capacity :=
      first.within _ ready.fits ready.inputHead (by rw [ready.outputBlank]; rfl)
    exact ⟨first, (parkedSkip_between first ready.parked initial).mono (by omega), ready, rfl,
      by simp, fun _ _ => rfl⟩
  | cons head tail ih =>
    have separate := List.pairwise_cons.mp disjoint
    obtain ⟨middle, writes, middleReady, input, output, saved⟩ := head.installs word inputLength
      capacity first ready stored (blank head (List.mem_cons_self ..))
      (budget head (List.mem_cons_self ..))
    have sameShape := (saved source head.source_outside).trans stored
    have untouched (a : FieldSetup n source) (inTail : a ∈ tail) (i : Fin n) (hi : i ∈ a.region) :
        i ∉ head.region := fun h => Set.disjoint_left.mp (separate.1 a inTail) h hi
    obtain ⟨last, rest, settled, joinedInput, values, outside⟩ :=
      ih middle middleReady sameShape separate.2 (fun a inTail i hi =>
        (saved _ (untouched a inTail i hi)).trans (blank a (List.mem_cons_of_mem _ inTail) i hi))
        (fun a inTail => budget a (List.mem_cons_of_mem _ inTail))
    refine ⟨last, writes.seq_parked (by omega) (ready.markers.cfg _) middleReady.parked rest,
      settled, joinedInput.trans input, ?_, ?_⟩
    · intro a member
      rcases List.mem_cons.mp member with eq | here
      · subst a
        exact (outside head.target (fun b hb h => untouched b hb _ h head.target_mem)).trans output
      · exact values a here
    · intro i h
      exact (outside i (fun a ha => h a (List.mem_cons_of_mem _ ha))).trans
        (saved i (h head (List.mem_cons_self ..)))

end RelativizedClasses
