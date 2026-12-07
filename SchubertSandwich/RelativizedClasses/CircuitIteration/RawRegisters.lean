import SchubertSandwich.RelativizedClasses.CircuitIteration.RawInterpreter
import SchubertSandwich.RelativizedClasses.ParallelGateDecoding
import SchubertSandwich.LinearProgramming.Words.Mul

/-! # Polynomial-time updates of the circuit-orbit binary registers -/

namespace RelativizedClasses.CircuitIteration

open Complexity Encodings LinearProgramming

/-- Pack a state, a binary clock, and a verdict with the immutable circuit code. -/
def rawPending (code state timer : List Bool) (hit : Bool) : List Bool :=
  false :: false :: pair code (state ++ timer ++ [hit])

private def rawSeed (code : List Bool) : List Bool :=
  let start := rawOrbitStart code
  rawPending code start (word (start.length + 1) (2 ^ start.length)) false

private def rawState (code registers : List Bool) : List Bool :=
  registers.take (rawOrbitStart code).length

private def rawTimer (code registers : List Bool) : List Bool :=
  let width := (rawOrbitStart code).length
  (registers.drop width).take (width + 1)

private def rawHit (code registers : List Bool) : Bool :=
  registers[2 * (rawOrbitStart code).length + 1]?.getD false

private def rawHitNow (code registers : List Bool) : Bool :=
  rawHit code registers ||
    (rawState code registers)[rawOrbitAcceptIndex code]?.getD false

private def rawUpdate (code registers : List Bool) : List Bool :=
  let state := rawState code registers
  let timer := rawTimer code registers
  let width := (rawOrbitStart code).length + 1
  if timer = word width 0 then finalWord (rawHit code registers)
  else
    let nextTimer := wsub timer (word width 1)
    let hit := rawHitNow code registers
    if nextTimer = word width 0 then finalWord hit
    else rawPending code (rawOrbitSuccessor readGate code state) nextTimer hit

/-- One total packed-word step enters the loop from the input seed, or updates its registers. -/
def rawOrbitRound (bits : List Bool) : List Bool :=
  if bits[1]?.getD false then rawSeed (bits.drop 2)
  else rawUpdate (pairFst (bits.drop 2)) (pairSnd (bits.drop 2))

private theorem prepend_mem_FP (b : Bool) {F : List Bool → List Bool} (hF : F ∈ FP) :
    (fun z => b :: F z) ∈ FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP [b]) hF

private theorem rawPending_mem_FP {C S T : List Bool → List Bool} {B : List Bool → Bool}
    (hC : C ∈ FP) (hS : S ∈ FP) (hT : T ∈ FP) (hB : (fun x => [B x]) ∈ FP) :
    (fun x => rawPending (C x) (S x) (T x) (B x)) ∈ FP :=
  prepend_mem_FP false (prepend_mem_FP false (mem_FP_pair hC
    (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP hS hT) hB)))

private theorem rawSeed_mem_FP {C : List Bool → List Bool} (hC : C ∈ FP) :
    (fun z => rawSeed (C z)) ∈ FP := by
  have hs := mem_FP_comp hC rawOrbitStart_mem_FP
  have hn := UnaryFn.length hs
  have hv := (WordFn.const (hn.add (UnaryFn.const 1)) 1).mul_pow hn
  have htimer : (fun z => word ((rawOrbitStart (C z)).length + 1)
      (2 ^ (rawOrbitStart (C z)).length)) ∈ FP := by
    simpa only [one_mul, Function.comp_apply] using hv.mem_FP
  exact rawPending_mem_FP hC hs htimer (constFn_mem_FP [false])

private theorem rawUpdate_mem_FP {C R : List Bool → List Bool} (hC : C ∈ FP) (hR : R ∈ FP) :
    (fun z => rawUpdate (C z) (R z)) ∈ FP := by
  have hn := UnaryFn.length (mem_FP_comp hC rawOrbitStart_mem_FP)
  have hW := hn.add (UnaryFn.const 1)
  have hstate := take_mem_FP hR hn
  have htimer := take_mem_FP (drop_mem_FP hR hn) hW
  have hzero := (WordFn.const hW 0).mem_FP
  have hunit := (WordFn.const hW 1).mem_FP
  have hindi := ((UnaryFn.const 2).mul hn).add (UnaryFn.const 1)
  have hhit := FPPred.getBit hR hindi
  have haccept := FPPred.getBit hstate (rawOrbitAcceptIndex_unary hC)
  have hor : (fun z => [rawHitNow (C z) (R z)]) ∈ FP := by
    have hp : FPPred (fun z => rawHitNow (C z) (R z) = true) := by
      refine (hhit.or haccept).of_iff fun z => ?_
      rw [rawHitNow, Bool.or_eq_true]
      rfl
    simpa only [Bool.decide_coe] using FPPred.flag_mem_FP hp
  have hout := rawOrbitSuccessor_mem_FP readGate (fun hwidth hp hi =>
    readGate_fpPred hwidth hp hi) hC hstate
  have hdec := wsub_mem_FP htimer hunit
  exact FPPred.ite_mem_FP (FPPred.eqString htimer hzero)
    (prepend_mem_FP true (getBit_mem_FP hR hindi))
    (FPPred.ite_mem_FP (FPPred.eqString hdec hzero) (prepend_mem_FP true hor)
      (rawPending_mem_FP hC hout hdec hor))

/-- Dense successor evaluation and a binary decrement make a round polynomial-time. -/
theorem rawOrbitRound_mem_FP : rawOrbitRound ∈ FP := by
  have htail := drop_mem_FP id_mem_FP (UnaryFn.const 2)
  exact FPPred.ite_mem_FP (FPPred.getBit id_mem_FP (UnaryFn.const 1)) (rawSeed_mem_FP htail)
    (rawUpdate_mem_FP (mem_FP_comp htail pairFst_mem_FP) (mem_FP_comp htail pairSnd_mem_FP))

/-- The raw bitstream model uses the explicit width of its recorded start vector. -/
abbrev RawOrbitState (code : List Bool) := Fin (rawOrbitStart code).length → Bool

/-- The typed start data is the serialized start vector in its given order. -/
def rawTypedStart (code : List Bool) : RawOrbitState code :=
  fun i => (rawOrbitStart code)[i.val]'i.isLt

/-- The typed successor takes the next vector from the total interpreter. -/
def rawTypedNext (code : List Bool) (prior : RawOrbitState code) : RawOrbitState code :=
  fun i => (rawOrbitSuccessor readGate code (List.ofFn prior))[i.val]'(by
    rw [rawOrbitSuccessor_length]
    exact i.isLt)

/-- The chosen accept bit, taking false outside the state vector. -/
def rawTest (code state : List Bool) : Bool :=
  state[rawOrbitAcceptIndex code]?.getD false

/-- Serialization of the typed start recovers the selected start bits. -/
theorem rawTypedStart_bits (code : List Bool) :
    List.ofFn (rawTypedStart code) = rawOrbitStart code := by
  apply List.ext_getElem
  · rw [List.length_ofFn]
  · intro j _ _
    rw [List.getElem_ofFn]
    rfl

/-- The typed successor agrees with the raw interpreter after writing the next vector. -/
theorem rawTypedNext_bits (code : List Bool) (state : RawOrbitState code) :
    List.ofFn (rawTypedNext code state) = rawOrbitSuccessor readGate code (List.ofFn state) := by
  apply List.ext_getElem
  · rw [List.length_ofFn, rawOrbitSuccessor_length]
  · intro j _ _
    rw [List.getElem_ofFn]
    rfl

/-- The encoded semantic register state used by the work-tape step. -/
def rawRegisterWord (code : List Bool)
    (reg : OrbitRegisters (rawOrbitStart code).length) : List Bool :=
  false :: false :: pair code reg.code

private theorem rawRegisterWord_parts (code : List Bool)
    (reg : OrbitRegisters (rawOrbitStart code).length) :
    rawRegisterWord code reg =
      rawPending code (List.ofFn reg.state)
        (Nat.toBitsLE ((rawOrbitStart code).length + 1) reg.remaining.val) reg.hit := rfl

private theorem rawState_read (code : List Bool)
    (reg : OrbitRegisters (rawOrbitStart code).length) :
    rawState code reg.code = List.ofFn reg.state := by
  rw [rawState, OrbitRegisters.code, List.append_assoc]
  exact List.take_left' (by rw [List.length_ofFn])

private theorem rawTimer_read (code : List Bool)
    (reg : OrbitRegisters (rawOrbitStart code).length) :
    rawTimer code reg.code = Nat.toBitsLE ((rawOrbitStart code).length + 1) reg.remaining.val := by
  dsimp only [rawTimer, OrbitRegisters.code]
  rw [List.append_assoc, List.drop_left' (by rw [List.length_ofFn]),
    List.take_left' (Nat.length_toBitsLE _ _)]

private theorem rawHit_read (code : List Bool)
    (reg : OrbitRegisters (rawOrbitStart code).length) : rawHit code reg.code = reg.hit := by
  unfold rawHit OrbitRegisters.code
  have hlen : (List.ofFn reg.state ++
      Nat.toBitsLE ((rawOrbitStart code).length + 1) reg.remaining.val).length =
      2 * (rawOrbitStart code).length + 1 := by
    simp only [List.length_append, List.length_ofFn, Nat.length_toBitsLE]
    omega
  rw [List.getElem?_append_right hlen.le, hlen, Nat.sub_self]
  rfl

private theorem timer_eq_zero (width : ℕ) (timer : Fin (2 ^ width)) :
    Nat.toBitsLE width timer.val = word width 0 ↔ timer.val = 0 := by
  have hzero : word width 0 = Nat.toBitsLE width 0 := word_natCast width 0
  rw [hzero]
  constructor
  · intro h
    have hv := congrArg Nat.fromBitsLE h
    rwa [Nat.fromBitsLE_toBitsLE timer.isLt,
      Nat.fromBitsLE_toBitsLE (Nat.pow_pos (by decide))] at hv
  · intro h
    rw [h]

private theorem timer_decrement (width : ℕ) (timer : ℕ) (ht : 0 < timer) :
    wsub (Nat.toBitsLE width timer) (word width 1) = Nat.toBitsLE width (timer - 1) := by
  rw [← word_natCast width timer, wsub_word, ← word_natCast]
  congr 1
  rw [Int.natCast_sub (by omega : 1 ≤ timer)]
  rfl

/-- The first step initializes the packed registers on every raw input. -/
theorem rawOrbitRound_seed (code : List Bool) :
    rawOrbitRound (pair [] code) = rawRegisterWord code
      (OrbitRegisters.init (rawTypedStart code)) := by
  change rawSeed code = _
  rw [rawRegisterWord_parts, rawSeed]
  simp only [OrbitRegisters.init, rawTypedStart_bits]
  have htimer := word_natCast ((rawOrbitStart code).length + 1)
    (2 ^ (rawOrbitStart code).length)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    congrArg (fun t => rawPending code (rawOrbitStart code) t false) htimer

/-- Updating the bitstream clock simulates the typed register step and emits its verdict
exactly when the timer reaches zero. -/
theorem rawOrbitRound_register (code : List Bool)
    (reg : OrbitRegisters (rawOrbitStart code).length) :
    rawOrbitRound (rawRegisterWord code reg) =
      let next := OrbitRegisters.advance (rawTypedNext code)
        (fun state => rawTest code (List.ofFn state)) reg
      if next.remaining.val = 0 then finalWord next.hit else rawRegisterWord code next := by
  change rawUpdate (pairFst (pair code reg.code)) (pairSnd (pair code reg.code)) = _
  rw [pairFst_pair, pairSnd_pair]
  simp only [rawUpdate, rawHitNow, rawState_read, rawTimer_read, rawHit_read, timer_eq_zero]
  by_cases ht : reg.remaining.val = 0
  · rw [ite_eq_left ht, OrbitRegisters.advance, ite_eq_left ht, ite_eq_left ht]
  · have hp : 0 < reg.remaining.val := Nat.pos_of_ne_zero ht
    rw [ite_eq_right ht, OrbitRegisters.advance, ite_eq_right ht,
      timer_decrement _ _ hp]
    have hf := timer_eq_zero ((rawOrbitStart code).length + 1)
      ⟨reg.remaining.val - 1, (Nat.sub_le _ _).trans_lt reg.remaining.isLt⟩
    dsimp only at hf ⊢
    by_cases hz : reg.remaining.val - 1 = 0
    · rw [ite_eq_left (hf.mpr hz), ite_eq_left hz]
      rfl
    · rw [ite_eq_right (fun hn => hz (hf.mp hn)), ite_eq_right hz,
        rawRegisterWord_parts, rawTypedNext_bits]
      rfl

end RelativizedClasses.CircuitIteration
