import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.VirtualPhaseWords

/-! # Start an indexed machine in a designated schedule phase -/

namespace RelativizedClasses

open Complexity

/-- A phased machine is initialized without writing its literal suffix. -/
noncomputable def startIndexedPhase {k : ℕ} (M : TM k) (low high : Bool) (record : ℕ)
    (shape : List Bool) (result literalCount allowance : ℕ) (metadata : List Bool) : List Bool :=
  phasedRecordFrame low high record (startVirtualPacket M (indexedWorkerHeader shape result)
    literalCount.bits (List.replicate allowance true) metadata)

/-- A compact descriptor and unary workspace allowance give a polynomial-time initial frame. -/
theorem startIndexedPhase_mem_FP {k : ℕ} (M : TM k) (low high : Bool)
    {Record Result LiteralCount Allowance : List Bool → ℕ} {Shape Metadata : List Bool → List Bool}
    (hr : (fun x => (Record x).bits) ∈ FP) (hs : Shape ∈ FP)
    (hi : (fun x => (Result x).bits) ∈ FP) (hl : (fun x => (LiteralCount x).bits) ∈ FP)
    (ha : UnaryFn Allowance) (hm : Metadata ∈ FP) :
    (fun x => startIndexedPhase M low high (Record x) (Shape x) (Result x) (LiteralCount x)
      (Allowance x) (Metadata x)) ∈ FP := by
  have hhead := mem_FP_pair (mem_FP_pair hs hi) (constFn_mem_FP [])
  exact phasedRecordFrame_mem_FP low high hr (startVirtualPacket_mem_FP M hhead hl ha.mem_FP hm)

end RelativizedClasses

