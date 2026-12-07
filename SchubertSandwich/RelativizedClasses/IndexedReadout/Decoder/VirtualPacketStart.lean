import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.VirtualPacketSpec

/-! # Starting a bounded virtual machine from compact fields -/

namespace RelativizedClasses

open Complexity CircuitIteration

/-- Initialize the machine from a short header, a binary literal count and a unary space
allowance. -/
noncomputable def startVirtualPacket {k : ℕ} (M : TM k)
    (header length allowance metadata : List Bool) : List Bool :=
  packVirtualWorker header length allowance metadata (virtualWorkerStart M (allowance.length + 3))

/-- The initial packet takes time polynomial in its compact fields and space allowance. -/
theorem startVirtualPacket_mem_FP {k : ℕ} (M : TM k)
    {H L A D : List Bool → List Bool} (hh : H ∈ FP) (hl : L ∈ FP) (ha : A ∈ FP) (hd : D ∈ FP) :
    (fun x => startVirtualPacket M (H x) (L x) (A x) (D x)) ∈ FP :=
  mem_FP_pair (mem_FP_pair hh (mem_FP_pair hl (mem_FP_pair ha hd)))
    (virtualWorkerStart_mem_FP M ((UnaryFn.length ha).add (UnaryFn.const 3)))

/-- Packed initialization uses the same zero-head dummy tape as the source semantics. -/
theorem startVirtualPacket_spec {k : ℕ} (M : TM k) (header metadata : List Bool)
    (length allowance : ℕ) :
    startVirtualPacket M header length.bits (List.replicate allowance true) metadata =
      (VirtualWorkerState.init M).packet header metadata length allowance := by
  simp only [startVirtualPacket, List.length_replicate, virtualWorkerStart_spec,
    VirtualWorkerState.packet, VirtualWorkerState.init]

/-- The machine trace projects to the original symbol-driven trace. -/
theorem VirtualWorkerState.reaches_configuration {k : ℕ} {M : TM k} {cells : ℕ → Γ}
    (worker : VirtualWorkerState M) (reach : VirtualWorkerState.reaches cells
      (VirtualWorkerState.init M) worker) :
    VirtualInputCfg.reaches M cells (VirtualInputCfg.init M) worker.configuration := by
  induction reach with
  | refl => exact Relation.ReflTransGen.refl
  | @tail prior next _ step ih =>
    have hstep : prior.configuration.step M
        (cells prior.configuration.inputHead) =
        some next.configuration := by
      unfold VirtualWorkerState.step at step
      cases hs : prior.configuration.step M
          (cells prior.configuration.inputHead) with
      | none => simp [hs] at step
      | some conf =>
        rw [hs, Option.map_some, Option.some.injEq] at step
        exact congrArg some (congrArg VirtualWorkerState.configuration step)
    exact ih.tail hstep

/-- The input length and head position contribute only their binary lengths to a frame. -/
theorem VirtualWorkerState.packet_length_le {k space length : ℕ} {M : TM k}
    (header metadata : List Bool) (literal : Fin length → Bool) (worker : VirtualWorkerState M)
    (decided : ∃ answer, DecidesBitWithin M (header ++ List.ofFn literal) answer space)
    (reach : VirtualWorkerState.reaches (indexedLiteralCells header literal)
      (VirtualWorkerState.init M) worker) :
    (worker.packet header metadata length space).length ≤
      4 * (header.length + length.size + space) + 2 * metadata.length + 16 +
        2 * (header.length + length + space + 1).size +
        windowStateWidth k (Fintype.card M.Q) (space + 3) := by
  obtain ⟨answer, decided⟩ := decided
  have hreach := worker.reaches_configuration reach
  rw [indexedLiteralCells_eq] at hreach
  have hrun := VirtualInputCfg.reaches_toCfg hreach
  rw [VirtualInputCfg.toCfg_init] at hrun
  have charge := decided.1 _ hrun
  have hn := VirtualInputCfg.workerWord_length_le M (header ++ List.ofFn literal)
    worker.configuration worker.lastInput charge
  simp only [List.length_append, List.length_ofFn] at hn
  simp only [VirtualWorkerState.packet, packVirtualWorker, pair_length, Nat.size_eq_bits_len,
    List.length_replicate] at ⊢
  simp only [pair_length, Nat.size_eq_bits_len] at hn
  omega

end RelativizedClasses

