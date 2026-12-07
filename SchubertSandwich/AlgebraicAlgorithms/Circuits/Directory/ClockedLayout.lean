import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.Padded.Setup
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.PairParkedRegisters

/-! # A directory frame with a separate unary geometry expansion phase -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Serialize the unchanged public shape together with the available unary geometry. -/
def clockedDirectoryShape (geometry : List Bool → ℕ) (raw : List Bool) : List Bool :=
  pair raw (List.replicate (geometry raw) true)

/-- Retain raw shape and geometry storage outside the padded directory's registers. -/
structure ClockedDirectoryMachines {family : List Bool → LayerSchedule}
    (directory : LayerDirectory family) (power : ℕ) (geometry : List Bool → ℕ) where
  /-- The padded connection directory operates on the widened shape word. -/
  inner : PaddedDirectoryMachines directory power
  /-- The raw numeric geometry is calculated compactly before allocating its unary word. -/
  clock : RegisterTransform (fun raw => (geometry raw).bits)

namespace ClockedDirectoryMachines

variable {family : List Bool → LayerSchedule} {h : LayerDirectory family}
  {power : ℕ} {geometry : List Bool → ℕ}

/-- The register count includes the inner directory frame, raw word, geometry pair and clock work
space. -/
noncomputable abbrev count (m : ClockedDirectoryMachines h power geometry) : ℕ :=
  m.inner.count + 3 + (m.clock.workCount + 2)

/-- Embed the inner directory registers at the start of the full frame. -/
noncomputable abbrev innerSlots (m : ClockedDirectoryMachines h power geometry) :
    Fin m.inner.count ↪ Fin m.count :=
  tapeSlice 0 _ _ (by unfold count; omega)

/-- The register holding the original public shape word. -/
noncomputable abbrev raw (m : ClockedDirectoryMachines h power geometry) : Fin m.count :=
  ⟨m.inner.count, by unfold count; omega⟩

/-- The two registers used to expand the binary geometry to unary. -/
noncomputable abbrev unarySlots (m : ClockedDirectoryMachines h power geometry) : Fin 2 ↪
    Fin m.count :=
  tapeSlice (m.inner.count + 1) _ _ (by unfold count; omega)

/-- The clock computation's registers following the raw shape and unary slots. -/
noncomputable abbrev scratchSlots (m : ClockedDirectoryMachines h power geometry) :
    Fin (m.clock.workCount + 2) ↪ Fin m.count :=
  tapeSlice (m.inner.count + 3) _ _ le_rfl

private theorem inner_has_four (m : ClockedDirectoryMachines h power geometry) :
    4 ≤ m.inner.count := by
  have last := (m.inner.parsed 3).isLt
  change 3 < m.inner.count at last
  omega

/-- The parser writes raw shape outside the inner frame and leaves its other fields in place. -/
noncomputable def parseSlots (m : ClockedDirectoryMachines h power geometry) : Fin 4 ↪ Fin
    m.count := by
  let slots : List (Fin m.count) :=
    [m.raw, m.innerSlots (m.inner.parsed 1), m.innerSlots (m.inner.parsed 2),
      m.innerSlots (m.inner.parsed 3)]
  have unique : slots.Nodup := by
    apply List.Nodup.of_map Fin.val
    have h := m.inner_has_four
    change [m.inner.count, 1, 2, 3].Nodup
    apply List.nodup_cons.mpr
    refine ⟨?_, by decide⟩
    intro member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    omega
  exact ⟨fun i => slots.get i, List.nodup_iff_injective_get.mp unique⟩

/-- The parser writes its shape field to the raw register. -/
theorem parseSlots_zero (m : ClockedDirectoryMachines h power geometry) :
    m.parseSlots 0 = m.raw := rfl

/-- The parser writes all other fields to their inner registers. -/
theorem parseSlots_nonzero (m : ClockedDirectoryMachines h power geometry) (i : Fin 4)
    (hi : i ≠ 0) :
    m.parseSlots i = m.innerSlots (m.inner.parsed i) := by
  fin_cases i
  · exact False.elim (hi rfl)
  · rfl
  · rfl
  · rfl

/-- The parser layout offsets only the raw shape field. -/
theorem parseSlots_val (m : ClockedDirectoryMachines h power geometry) (i : Fin 4) :
    (m.parseSlots i).val = if i = 0 then m.inner.count else i.val := by
  by_cases hi : i = 0
  · subst i
    rw [parseSlots_zero, ite_eq_left rfl]
  · rw [parseSlots_nonzero _ _ hi, ite_eq_right hi]
    simp only [tapeSlice_val, Nat.zero_add]

/-- Pair the raw shape and unary geometry, then present the pair as shape zero. -/
noncomputable def pairSlots (m : ClockedDirectoryMachines h power geometry) : Fin 3 ↪ Fin m.count :=
  registerTriple m.raw (m.unarySlots 1) (m.innerSlots (m.inner.parsed 0))
    (by
      intro eq
      have a := congrArg Fin.val eq
      change m.inner.count = m.inner.count + 2 at a
      omega)
    (by
      intro eq
      have a := congrArg Fin.val eq
      change m.inner.count = 0 at a
      have h := m.inner_has_four
      omega)
    (by
      intro eq
      have a := congrArg Fin.val eq
      change m.inner.count + 2 = 0 at a
      omega)

/-- The first operand of the pairing step is the raw shape word. -/
theorem pairSlots_first (m : ClockedDirectoryMachines h power geometry) :
    m.pairSlots 0 = m.raw := rfl

/-- The second operand of the pairing step is the unary geometry word. -/
theorem pairSlots_second (m : ClockedDirectoryMachines h power geometry) :
    m.pairSlots 1 = m.unarySlots 1 := rfl

/-- The paired word is written to the inner directory's shape slot. -/
theorem pairSlots_result (m : ClockedDirectoryMachines h power geometry) :
    m.pairSlots 2 = m.innerSlots (m.inner.parsed 0) := rfl

/-- Only the unary budget is expanded; the original tags and addresses stay parked. -/
noncomputable def expandTM (m : ClockedDirectoryMachines h power geometry) : TM m.count :=
  seqTM (writeClockFieldTM m.clock m.raw m.scratchSlots m.unarySlots)
    (pairParkedRegistersTM m.pairSlots)

/-- Parse the external request, install the expanded shape, then fill the inner directory fields. -/
noncomputable def setup (m : ClockedDirectoryMachines h power geometry) : TM m.count :=
  seqTM (seqTM (initializeDirectoryTM m.parseSlots) m.expandTM)
    (embedWorkTM m.inner.fillFieldsTM m.innerSlots)

/-- The existing tag dispatcher runs on the same parked query after shape expansion. -/
noncomputable def response (m : ClockedDirectoryMachines h power geometry) : TM m.count :=
  embedWorkTM (registerTagTM (m.inner.parsed 1) 1 m.inner.branch) m.innerSlots

end ClockedDirectoryMachines

end RelativizedClasses
