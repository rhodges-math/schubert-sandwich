import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Arithmetic.FieldSetup
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.ConsecutiveTapeBlocks
import Mathlib.Data.List.OfFn

/-! # Allocating private blocks for a fixed list of shape fields -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- A shape field can be stored as its computed word or expanded to a unary clock. -/
structure ArithmeticFieldSpec where
  /-- The compact field function. -/
  compute : List Bool → List Bool
  /-- Its deterministic transducer. -/
  writer : RegisterTransform compute
  /-- Whether the resulting register is a width clock. -/
  expand : Bool

/-- The final word placed in the field register. -/
def ArithmeticFieldSpec.output (spec : ArithmeticFieldSpec) (word : List Bool) : List Bool :=
  if spec.expand then List.replicate (Nat.fromBitsLE (spec.compute word)) true else
    spec.compute word

/-- The exact size and time conditions needed by this field's implementation. -/
def ArithmeticFieldSpec.cost (spec : ArithmeticFieldSpec) (word : List Bool) (capacity : ℕ)
    : Prop :=
  word.length + 1 ≤ capacity ∧ 1 + spec.writer.timeBound.eval word.length ≤ capacity ∧
    (spec.expand = true →
      2 * (Nat.fromBitsLE (spec.compute word) + (spec.compute word).length + 4) + 2 ≤ capacity)

/-- Fixed storage for a label register, payload registers, and private field blocks. -/
abbrev arithmeticTapeCount (payload fields block : ℕ) := 1 + payload + fields * (block + 1)

private def fieldBlockStart {m : ℕ} (payload block : ℕ) (index : Fin m) : ℕ :=
  1 + payload + index.val * (block + 1)

private theorem fieldBlock_room {m payload block : ℕ} (index : Fin m) :
    fieldBlockStart payload block index + (block + 1) ≤ arithmeticTapeCount payload m block := by
  have h := Nat.mul_le_mul_right (block + 1) (Nat.succ_le_of_lt index.isLt)
  simp only [Nat.succ_mul, fieldBlockStart, arithmeticTapeCount] at *
  omega

/-- Each advertised field occupies its own payload register, leaving register zero as the source. -/
def arithmeticFieldTarget {m payload block : ℕ} (_room : m ≤ payload) (i : Fin m) :
    Fin (arithmeticTapeCount payload m block) :=
  ⟨1 + i.val, by
    change 1 + i.val < 1 + payload + m * (block + 1)
    have h := i.isLt
    omega⟩

private def fieldTemp {m payload block : ℕ} (i : Fin m) :
    Fin (arithmeticTapeCount payload m block) :=
  ⟨fieldBlockStart payload block i + block, by
    have h := fieldBlock_room (block := block) (payload := payload) i
    omega⟩

private abbrev fieldPrivateSlots {m payload block : ℕ} (i : Fin m)
    (spec : ArithmeticFieldSpec) (budget : spec.writer.workCount + 2 ≤ block) :
    Fin (spec.writer.workCount + 2) ↪ Fin (arithmeticTapeCount payload m block) :=
  tapeSlice (fieldBlockStart payload block i) _ _ (by
    have h := fieldBlock_room (block := block) (payload := payload) i
    omega)

private theorem fieldTemp_different {m payload block : ℕ} (room : m ≤ payload) (i : Fin m) :
    fieldTemp (payload := payload) (block := block) i ≠ arithmeticFieldTarget room i := by
  intro eq
  have h := congrArg Fin.val eq
  have lo := i.isLt
  change fieldBlockStart payload block i + block = 1 + i.val at h
  simp only [fieldBlockStart] at h
  omega

private abbrev clockDestSlots {m payload block : ℕ} (room : m ≤ payload) (i : Fin m) :
    Fin 2 ↪ Fin (arithmeticTapeCount payload m block) :=
  registerPair (fieldTemp i) (arithmeticFieldTarget room i) (fieldTemp_different room i)

/-- Assign a field producer a private block and its advertised payload destination. -/
noncomputable def reservedField {m payload block : ℕ} (room : m ≤ payload) (i : Fin m)
    (spec : ArithmeticFieldSpec) (budget : spec.writer.workCount + 2 ≤ block) :
    FieldSetup (arithmeticTapeCount payload m block) 0 := by
  let auxiliary := fieldPrivateSlots (payload := payload) (block := block) i spec budget
  let target := arithmeticFieldTarget (block := block) room i
  have originalOutside : (0 : Fin (arithmeticTapeCount payload m block)) ∉ Set.range auxiliary := by
    intro inside
    have h := ((mem_tapeSlice _ _).mp inside).1
    change fieldBlockStart payload block i ≤ 0 at h
    simp only [fieldBlockStart] at h
    omega
  have targetOutside : target ∉ Set.range auxiliary := by
    intro inside
    have h := ((mem_tapeSlice _ _).mp inside).1
    change fieldBlockStart payload block i ≤ 1 + i.val at h
    have lo := i.isLt
    simp only [fieldBlockStart] at h
    omega
  have sourceTarget : (0 : Fin (arithmeticTapeCount payload m block)) ≠ target := by
    intro eq
    have e := congrArg Fin.val eq
    change 0 = 1 + i.val at e
    omega
  if spec.expand = true then
    let output := clockDestSlots (block := block) room i
    have sourceOut : (0 : Fin (arithmeticTapeCount payload m block)) ∉ Set.range output := by
      intro inside
      rcases (mem_registerPair _ _).mp inside with h | h
      · have e := congrArg Fin.val h
        change 0 = fieldBlockStart payload block i + block at e
        simp only [fieldBlockStart] at e
        omega
      · exact sourceTarget h
    have clockOutside (j : Fin 2) : output j ∉ Set.range auxiliary := by
      fin_cases j
      · intro inside
        have h := ((mem_tapeSlice _ _).mp inside).2
        change fieldBlockStart payload block i + block <
          fieldBlockStart payload block i + (spec.writer.workCount + 2) at h
        omega
      · exact targetOutside
    exact clockFieldSetup spec.writer 0 auxiliary output originalOutside sourceOut clockOutside
  else
    exact shortFieldSetup spec.writer 0 target auxiliary originalOutside targetOutside sourceTarget

/-- Regardless of the representation chosen for this field, its advertised target is fixed. -/
theorem reservedField_target {m payload block : ℕ} (room : m ≤ payload) (i : Fin m)
    (spec : ArithmeticFieldSpec) (budget : spec.writer.workCount + 2 ≤ block) :
    (reservedField room i spec budget).target = arithmeticFieldTarget room i := by
  unfold reservedField
  dsimp only
  split <;> rfl

/-- The selected machine writes the intended word or unary clock. -/
theorem reservedField_value {m payload block : ℕ} (room : m ≤ payload) (i : Fin m)
    (spec : ArithmeticFieldSpec) (budget : spec.writer.workCount + 2 ≤ block) (word : List Bool) :
    (reservedField room i spec budget).value word = spec.output word := by
  by_cases expanded : spec.expand = true <;>
    simp [reservedField, ArithmeticFieldSpec.output, expanded, clockFieldSetup, shortFieldSetup]

/-- Abstract size information supplies every bound required by the physical field installer. -/
theorem reservedField_cost {m payload block : ℕ} (room : m ≤ payload) (i : Fin m)
    (spec : ArithmeticFieldSpec) (budget : spec.writer.workCount + 2 ≤ block) (word : List Bool)
    (capacity : ℕ) (fits : spec.cost word capacity) :
    (reservedField room i spec budget).cost word capacity := by
  unfold reservedField
  dsimp only
  split
  · rename_i expanded
    exact ⟨fits.1, fits.2.1, fits.2.2 expanded⟩
  · exact ⟨fits.1, fits.2.1⟩


/-- Every touched tape lies either at the advertised destination or in the private block. -/
theorem reservedField_region {m payload block : ℕ} (room : m ≤ payload) (i : Fin m)
    (spec : ArithmeticFieldSpec) (budget : spec.writer.workCount + 2 ≤ block)
    (j : Fin (arithmeticTapeCount payload m block))
    (inside : j ∈ (reservedField room i spec budget).region) :
    j.val = 1 + i.val ∨
      fieldBlockStart payload block i ≤ j.val ∧ j.val < fieldBlockStart payload block i +
        block + 1 := by
  have privateTape (h : j ∈ Set.range (fieldPrivateSlots i spec budget)) :
      fieldBlockStart payload block i ≤ j.val ∧
        j.val < fieldBlockStart payload block i + block + 1 := by
    obtain ⟨start, finish⟩ := (mem_tapeSlice _ _).mp h
    exact ⟨start, by omega⟩
  unfold reservedField at inside
  dsimp only at inside
  split at inside
  · change j ∈ Set.range (fieldPrivateSlots i spec budget) ∪ Set.range (clockDestSlots room i)
      at inside
    rcases inside with h | h
    · exact Or.inr (privateTape h)
    · rcases (mem_registerPair _ _).mp h with h | h
      · right
        rw [h]
        change fieldBlockStart payload block i ≤ fieldBlockStart payload block i + block ∧
          fieldBlockStart payload block i + block < fieldBlockStart payload block i + block + 1
        omega
      · left
        rw [h]
        rfl
  · change j ∈ Set.range (fieldPrivateSlots i spec budget) ∪ {arithmeticFieldTarget room i}
      at inside
    rcases inside with h | h
    · exact Or.inr (privateTape h)
    · left
      change j = arithmeticFieldTarget room i at h
      rw [h]
      rfl

private theorem reservedFields_separated {m payload block : ℕ} (room : m ≤ payload)
    (i j : Fin m) (before : i < j) (left right : ArithmeticFieldSpec)
    (leftBudget : left.writer.workCount + 2 ≤ block)
    (rightBudget : right.writer.workCount + 2 ≤ block) :
    Disjoint (reservedField room i left leftBudget).region (reservedField room j right
      rightBudget).region := by
  rw [Set.disjoint_left]
  intro tape inLeft inRight
  have iSmall := i.isLt
  have jSmall := j.isLt
  have order : i.val < j.val := before
  have separated :
      fieldBlockStart payload block i + block + 1 ≤ fieldBlockStart payload block j := by
    have growing := Nat.mul_le_mul_right (block + 1) (Nat.succ_le_of_lt order)
    simp only [fieldBlockStart, Nat.succ_mul] at *
    omega
  rcases reservedField_region room i left leftBudget tape inLeft with l | l <;>
    rcases reservedField_region room j right rightBudget tape inRight with r | r <;>
    simp only [fieldBlockStart] at l r separated <;> omega

/-- Each field is independently executable and has a disjoint scratch region. -/
noncomputable def reservedFieldPlan {m payload block : ℕ} (room : m ≤ payload)
    (fields : Fin m → ArithmeticFieldSpec)
    (budget : ∀ i, (fields i).writer.workCount + 2 ≤ block) :
    List (FieldSetup (arithmeticTapeCount payload m block) 0) :=
  List.ofFn fun i => reservedField room i (fields i) (budget i)

/-- Execute a reserved plan on a frame whose registers, other than the shape, are blank. -/
theorem reservedFieldPlan_between {m payload block inputLength capacity : ℕ} (room : m ≤ payload)
    (fields : Fin m → ArithmeticFieldSpec) (budget : ∀ i, (fields i).writer.workCount + 2 ≤ block)
    (frame : MachineTapes (arithmeticTapeCount payload m block)) (word : List Bool)
    (ready : RegisterFrameReady frame inputLength capacity)
    (source : frame.work 0 = registerWord word)
    (blank : ∀ i, i ≠ 0 → frame.work i = parkedBlank)
    (fits : ∀ i, (fields i).cost word capacity) :
    ∃ finish, WorkspaceBetween (fieldSetupTM (reservedFieldPlan room fields budget)) frame finish
        inputLength (4 * capacity + 5) ∧
      RegisterFrameReady finish inputLength capacity ∧ finish.input = frame.input ∧
      (∀ i, finish.work (arithmeticFieldTarget room i) = registerWord ((fields i).output word)) ∧
      (∀ i, m + 1 ≤ i.val → i.val ≤ payload → finish.work i = parkedBlank) ∧
      finish.work 0 = frame.work 0 := by
  let plan := reservedFieldPlan room fields budget
  have disjoint : plan.Pairwise (fun a b => Disjoint a.region b.region) := by
    apply List.pairwise_ofFn.mpr
    intro i j order
    exact reservedFields_separated room i j order _ _ (budget i) (budget j)
  have free : ∀ a ∈ plan, ∀ i ∈ a.region, frame.work i = parkedBlank := by
    intro a ha i inside
    exact blank i (fun eq => a.source_outside (eq ▸ inside))
  have time : ∀ a ∈ plan, a.cost word capacity := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact reservedField_cost room i _ (budget i) word capacity (fits i)
  obtain ⟨finish, run, settled, same, installed, outside⟩ :=
    fieldSetup_between plan frame word ready source disjoint free time
  refine ⟨finish, run, settled, same, ?_, ?_, ?_⟩
  · intro i
    have h := installed (reservedField room i (fields i) (budget i)) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    rwa [reservedField_target, reservedField_value] at h
  · intro tape spare noScratch
    have notUsed : ∀ a ∈ plan, tape ∉ a.region := by
      intro a ha inside
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      have small := i.isLt
      rcases reservedField_region room i _ (budget i) _ inside with h | h
      · omega
      · simp only [fieldBlockStart] at h
        omega
    exact (outside tape notUsed).trans (blank tape (fun eq => by
      rw [eq] at spare
      change m + 1 ≤ 0 at spare
      omega))
  · exact outside 0 (fun a _ => a.source_outside)

end RelativizedClasses
