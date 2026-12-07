import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.ClockedLayout

/-! # Expand only the shape register and preserve the gate coordinates -/

namespace RelativizedClasses

open Complexity Complexity.TM

namespace ClockedDirectoryMachines

variable {family : List Bool → LayerSchedule} {h : LayerDirectory family}
  {power : ℕ} {geometry : List Bool → ℕ}

/-- Space for the short binary computation, one unary clock, and one exact pair. -/
structure GeometryBudget (m : ClockedDirectoryMachines h power geometry)
    (raw : List Bool) (cap : ℕ) : Prop where
  width : raw.length + 1 ≤ cap
  compute : 1 + m.clock.timeBound.eval raw.length ≤ cap
  expansion : 2 * (geometry raw + (geometry raw).bits.length + 4) + 2 ≤ cap
  pairing : pairInputWorkTime raw (List.replicate (geometry raw) true) + 1 ≤ cap

private theorem writeOutside (m : ClockedDirectoryMachines h power geometry)
    (i : Fin m.count) (below : i.val < m.inner.count + 1) :
    i ∉ Set.range m.scratchSlots ∧ i ∉ Set.range m.unarySlots := by
  constructor
  · rintro ⟨j, eq⟩
    have e := congrArg Fin.val eq
    change m.inner.count + 3 + j.val = i.val at e
    omega
  · rintro ⟨j, eq⟩
    have e := congrArg Fin.val eq
    change m.inner.count + 1 + j.val = i.val at e
    omega

private theorem pairOutside (m : ClockedDirectoryMachines h power geometry)
    (i : Fin m.inner.count) (nonzero : i.val ≠ 0) :
    m.innerSlots i ∉ Set.range m.pairSlots := by
  rintro ⟨j, eq⟩
  have e := congrArg Fin.val eq
  fin_cases j
  · change m.inner.count = 0 + i.val at e
    have below := i.isLt
    omega
  · change (m.inner.count + 1) + 1 = 0 + i.val at e
    have below := i.isLt
    omega
  · change 0 = 0 + i.val at e
    omega

/-- The expansion writes the precise internal packet and leaves all other inner registers intact. -/
theorem expand_between (m : ClockedDirectoryMachines h power geometry)
    (raw : List Bool) {inputLength cap : ℕ} (entry : MachineTapes m.count)
    (ready : RegisterFrameReady entry inputLength cap)
    (stored : entry.work m.raw = registerWord raw)
    (fresh : ∀ i, m.inner.count < i.val → entry.work i = parkedBlank)
    (shapeBlank : entry.work (m.innerSlots (m.inner.parsed 0)) = parkedBlank)
    (cost : m.GeometryBudget raw cap) :
    ∃ finish, WorkspaceBetween m.expandTM entry finish inputLength (4 * cap + 5) ∧
      RegisterFrameReady finish inputLength cap ∧
      finish.work (m.innerSlots (m.inner.parsed 0)) = registerWord (clockedDirectoryShape
        geometry raw) ∧
      ∀ i : Fin m.inner.count, i.val ≠ 0 → finish.work (m.innerSlots i) = entry.work
        (m.innerSlots i) := by
  have rawOutside := (m.writeOutside m.raw (by change m.inner.count < m.inner.count + 1; omega)).1
  have unaryOutside (j : Fin 2) : m.unarySlots j ∉ Set.range m.scratchSlots := by
    rintro ⟨i, eq⟩
    have e := congrArg Fin.val eq
    change m.inner.count + 3 + i.val = m.inner.count + 1 + j.val at e
    have hj := j.isLt
    omega
  obtain ⟨middle, wrote, middleReady, _, clockWord, kept⟩ :=
    writeClockField_between m.clock m.raw m.scratchSlots m.unarySlots rawOutside unaryOutside
      entry ready raw stored (fun i => fresh _ (by
        change m.inner.count < m.inner.count + 3 + i.val; omega))
      (fun i => fresh _ (by change m.inner.count < m.inner.count + 1 + i.val; omega))
      cost.width cost.compute (by rw [Nat.fromBitsLE_bits]; exact cost.expansion)
  have keep (i : Fin m.count) (below : i.val < m.inner.count + 1) : middle.work i = entry.work i :=
    kept i (m.writeOutside i below).1 (m.writeOutside i below).2
  have keptRaw : middle.work (m.pairSlots 0) = registerWord raw := by
    rw [m.pairSlots_first, keep _ (by change m.inner.count < m.inner.count + 1; omega), stored]
  have clock : middle.work (m.pairSlots 1) = registerWord (List.replicate (geometry raw) true) := by
    rw [m.pairSlots_second]
    exact clockWord.trans (by rw [Nat.fromBitsLE_bits])
  have blank : middle.work (m.pairSlots 2) = parkedBlank := by
    rw [m.pairSlots_result, keep _ (by change 0 < m.inner.count + 1; omega), shapeBlank]
  obtain ⟨finish, paired, parked, marks, fit, sameInput, output, shape, outside⟩ :=
    pairParkedRegisters_run m.pairSlots middle raw (List.replicate (geometry raw) true)
      inputLength cap
      middleReady.parked middleReady.markers middleReady.fits middleReady.inputHead
        middleReady.outputBlank
      keptRaw clock blank cost.pairing
  have finishReady : RegisterFrameReady finish inputLength cap := by
    refine ⟨parked, marks, fit, ?_, output⟩
    rw [sameInput]
    exact middleReady.inputHead
  refine ⟨finish, wrote.seq_parked (by omega) (ready.markers.cfg _) middleReady.parked
    (paired.mono (by omega)), finishReady, ?_, fun i hi => ?_⟩
  · exact (congrArg finish.work m.pairSlots_result).symm.trans shape
  · refine (outside _ (m.pairOutside i hi)).trans (keep _ ?_)
    change 0 + i.val < m.inner.count + 1
    have e := i.isLt
    omega

end ClockedDirectoryMachines

end RelativizedClasses
