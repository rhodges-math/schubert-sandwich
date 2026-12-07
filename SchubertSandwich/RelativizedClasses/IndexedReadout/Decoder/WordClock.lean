import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.RecordWordPSpace
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.CappedWordOrbit
import SchubertSandwich.Encodings.IntEncode
import SchubertSandwich.RelativizedClasses.Lengths

/-! # A binary clock for the total polynomial-space word interpreter -/

namespace RelativizedClasses

open Complexity CircuitIteration LinearProgramming Encodings Function

/-- Hold the immutable source word, the current packed state and a binary clock. -/
structure WordClockFrame where
  /-- The immutable source word. -/
  source : List Bool
  /-- The current packed state. -/
  state : List Bool
  /-- The clock value. -/
  time : ℕ

/-- Pack a stage of the interpreter using the usual binary clock numeral. -/
def WordClockFrame.code (frame : WordClockFrame) : List Bool :=
  pair frame.source (pair frame.state frame.time.bits)

/-- Take one guarded step or return a verdict. -/
def wordClockController (step : List Bool → List Bool) (bound : Polynomial ℕ) :
    RecordController WordClockFrame where
  localAction frame :=
    if frame.state = finalWord true then .answer true
    else if frame.time = 0 then .answer false
    else .next ⟨frame.source, cappedWordNext step (bound.eval frame.source.length) frame.state,
      frame.time - 1⟩
  resume frame _ := frame
  index _ := 0

/-- The clock starts at a power of two larger than the number of live packed states. -/
def initialWordClock (bound : Polynomial ℕ) (source : List Bool) : WordClockFrame :=
  ⟨source, pair [] source, 2 ^ (bound.eval source.length + 1)⟩

private def clockWordAction (step : List Bool → List Bool) (bound : Polynomial ℕ)
    (code : List Bool) : List Bool :=
  let source := pairFst code
  let state := pairFst (pairSnd code)
  let timer := pairSnd (pairSnd code)
  if state = finalWord true then [false, false, true]
  else if Nat.fromBitsLE timer = 0 then [false, false, false]
  else true :: false :: pair source
    (pair (cappedWordNext step (bound.eval source.length) state) (binaryAddressPred timer))

/-- Clock bookkeeping and the guarded update take polynomial time. -/
theorem clockWordAction_mem_FP {step : List Bool → List Bool} (hs : step ∈ FP)
    (bound : Polynomial ℕ) : clockWordAction step bound ∈ FP := by
  have hstate := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have htime := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have hnext := mem_FP_comp hstate hs
  have hBound := (polynomialLength_unary bound).comp pairFst_mem_FP
  have hguard := FPPred.le (UnaryFn.length hnext) hBound
  have hcapped := FPPred.ite_mem_FP hguard hnext (constFn_mem_FP (finalWord false))
  have hpred := mem_FP_comp htime binaryAddressPred_mem_FP
  have hbody := mem_FP_pair pairFst_mem_FP (mem_FP_pair hcapped hpred)
  have htagged := Cobham.appendFn_mem_FP (constFn_mem_FP [true, false]) hbody
  have hzero : FPPred (fun z => Nat.fromBitsLE (pairSnd (pairSnd z)) = 0) :=
    (binaryAddressLt_fpPred (constFn_mem_FP []) htime).not.of_iff fun z => by
      let time := Nat.fromBitsLE (pairSnd (pairSnd z))
      change (¬0 < time) ↔ time = 0
      omega
  exact FPPred.ite_mem_FP (FPPred.eqString hstate (constFn_mem_FP (finalWord true)))
    (constFn_mem_FP [false, false, true])
    (FPPred.ite_mem_FP hzero (constFn_mem_FP [false, false, false]) htagged)

/-- The packed clock uses the fixed word-controller driver. -/
def wordClockProgram (step : List Bool → List Bool) (bound : Polynomial ℕ) : RecordWordProgram :=
  ⟨fun source => true :: (initialWordClock bound source).code, clockWordAction step bound,
    fun _ => [], pairFst⟩

private theorem initialWordClock_timeBits (bound : Polynomial ℕ) (source : List Bool) :
    (initialWordClock bound source).time.bits =
      pow2Str (bound.eval source.length + 2) (bound.eval source.length + 1) := by
  let i := bound.eval source.length + 1
  change (2 ^ i).bits = _
  have hsize : (2 ^ i).size = i + 1 := Nat.size_pow
  rw [← Nat.toBitsLE_size, hsize]
  have hp : (2 : ℕ) ^ i < 2 ^ (i + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self i)
  symm
  apply (eq_toBitsLE_iff hp).mpr
  exact ⟨length_pow2Str _ _, by rw [binValLE_pow2Str (by omega : i < i + 1)]⟩

/-- The power-of-two seed writes one bit at its polynomial-size position. -/
theorem wordClockProgram_boot_mem_FP (step : List Bool → List Bool) (bound : Polynomial ℕ) :
    (wordClockProgram step bound).boot ∈ FP := by
  have hb := polynomialLength_unary bound
  have ht := pow2Str_mem_FP (hb.add (UnaryFn.const 2)) (hb.add (UnaryFn.const 1))
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (constFn_mem_FP [true])
    (mem_FP_pair id_mem_FP (mem_FP_pair (mem_FP_pair (constFn_mem_FP []) id_mem_FP) ht))) ?_
  intro x
  change true :: pair x (pair (pair [] x) _) = true :: (initialWordClock bound x).code
  rw [WordClockFrame.code, initialWordClock_timeBits]
  rfl

/-- The physical operator's direct field reads agree with the typed local clock state. -/
theorem wordClockProgram_action_code (step : List Bool → List Bool) (bound : Polynomial ℕ)
    (frame : WordClockFrame) :
    (wordClockProgram step bound).action frame.code =
      ((wordClockController step bound).localAction frame).code WordClockFrame.code := by
  unfold wordClockProgram clockWordAction WordClockFrame.code
  simp only [pairFst_pair, pairSnd_pair, Nat.fromBitsLE_bits, binaryAddressPred_bits]
  rw [wordClockController]
  split
  · rename_i ha
    simp [ha, RecordAction.code]
  · rename_i ha
    simp only [ite_eq_right ha]
    split
    · simp [RecordAction.code]
    · simp [RecordAction.code]

end RelativizedClasses
