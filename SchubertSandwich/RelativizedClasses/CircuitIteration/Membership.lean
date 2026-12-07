import SchubertSandwich.RelativizedClasses.CircuitIteration.LoopSpace
import SchubertSandwich.RelativizedClasses.CircuitIteration.RawRegisters

/-! # Polynomial-space membership of the dense circuit orbit language -/

namespace RelativizedClasses.CircuitIteration

open Complexity Encodings Function

/-- Scanning an orbit commutes with a representation on which the step and test agree. -/
theorem scanOrbit_encode {α β : Type*} (next : α → α) (test : α → Bool) (encode : α → β)
    (step : β → β) (check : β → Bool) (hstep : ∀ s, step (encode s) = encode (next s))
    (htest : ∀ s, check (encode s) = test s) (rounds : ℕ) (start : α) :
    scanOrbit step check rounds (encode start) = scanOrbit next test rounds start := by
  induction rounds generalizing start with
  | zero => rfl
  | succ n ih => simp only [scanOrbit, hstep, htest, ih]

/-- Perform a finite-state orbit test with a total interpretation of the circuit word. -/
def CircuitOrbit : Language :=
  {code | scanOrbit (rawOrbitSuccessor readGate code) (rawTest code)
    (2 ^ (rawOrbitStart code).length) (rawOrbitStart code) = true}

/-- On a canonical word the language asks whether the encoded circuit ever reaches its flag. -/
theorem circuitOrbit_code (ins : OrbitInstance) : ins.code ∈ CircuitOrbit ↔ ins.Accepts := by
  have ht (state : Fin ins.circuit.literalCount → Bool) :
      rawTest ins.code (List.ofFn state) = ins.test state := by
    rw [rawTest, rawOrbitAcceptIndex_code, List.getElem?_eq_getElem (by
      rw [List.length_ofFn]; exact ins.accept.isLt), Option.getD_some, List.getElem_ofFn]
    rfl
  change scanOrbit (rawOrbitSuccessor readGate ins.code) (rawTest ins.code)
    (2 ^ (rawOrbitStart ins.code).length) (rawOrbitStart ins.code) = true ↔ _
  rw [rawOrbitStart_code, List.length_ofFn,
    scanOrbit_encode ins.next ins.test List.ofFn (rawOrbitSuccessor readGate ins.code)
      (rawTest ins.code)
      (rawOrbitSuccessor_code readGate (fun prior g => readGate_code prior g) ins) ht,
    scanOrbit_eq_true, ins.accepts_iff_bounded]

private def rawRegistersAt (code : List Bool) (j : ℕ) :
    OrbitRegisters (rawOrbitStart code).length :=
  (OrbitRegisters.advance (rawTypedNext code) (fun s => rawTest code (List.ofFn s)))^[j]
    (OrbitRegisters.init (rawTypedStart code))

private theorem rawRegistersAt_succ (code : List Bool) (j : ℕ) :
    rawRegistersAt code (j + 1) =
      OrbitRegisters.advance (rawTypedNext code) (fun s => rawTest code (List.ofFn s))
        (rawRegistersAt code j) :=
  Function.iterate_succ_apply' _ _ _

private theorem rawRegistersAt_remaining (code : List Bool) {j : ℕ}
    (h : j ≤ 2 ^ (rawOrbitStart code).length) :
    (rawRegistersAt code j).remaining.val = 2 ^ (rawOrbitStart code).length - j :=
  (OrbitRegisters.scan_after (rawTypedNext code) (fun s => rawTest code (List.ofFn s))
    (OrbitRegisters.init (rawTypedStart code)) j h).1

private def rawWords (code : List Bool) : ℕ → List Bool
  | 0 => pair [] code
  | j + 1 =>
    if j < 2 ^ (rawOrbitStart code).length then rawRegisterWord code (rawRegistersAt code j)
    else finalWord (rawRegistersAt code j).hit

private theorem rawWords_step (code : List Bool) :
    ∀ j ≤ 2 ^ (rawOrbitStart code).length,
      rawWords code (j + 1) = rawOrbitRound (rawWords code j) := by
  intro j hj
  cases j with
  | zero =>
    have hp : 0 < 2 ^ (rawOrbitStart code).length := Nat.pow_pos (by decide)
    simp only [rawWords, ite_eq_left hp, rawOrbitRound_seed, rawRegistersAt, iterate_zero, id_eq]
  | succ j =>
    have hj' : j < 2 ^ (rawOrbitStart code).length := by omega
    simp only [rawWords, ite_eq_left hj', rawOrbitRound_register, ← rawRegistersAt_succ]
    have htimer := rawRegistersAt_remaining code hj
    by_cases hnext : j + 1 < 2 ^ (rawOrbitStart code).length
    · rw [ite_eq_left hnext, ite_eq_right (by omega)]
    · rw [ite_eq_right hnext, ite_eq_left (by omega)]

private theorem rawWords_length (code : List Bool) (j : ℕ) :
    (rawWords code j).length ≤ 4 * code.length + 6 := by
  have hsize : (rawOrbitStart code).length ≤ code.length :=
    (pairFst_length_le _).trans (pairSnd_length_le _)
  cases j with
  | zero => simp only [rawWords, pair_length, List.length_nil, Nat.mul_zero, Nat.zero_add]; omega
  | succ j =>
    simp only [rawWords]
    split
    · simp only [rawRegisterWord, List.length_cons, pair_length, OrbitRegisters.length_code]
      omega
    · change 2 ≤ 4 * code.length + 6
      omega

private theorem rawFinalCorrect (code : List Bool) :
    code ∈ CircuitOrbit ↔ (rawRegistersAt code (2 ^ (rawOrbitStart code).length)).hit = true := by
  let steps := 2 ^ (rawOrbitStart code).length
  have h := (OrbitRegisters.scan_after (rawTypedNext code)
    (fun s => rawTest code (List.ofFn s)) (OrbitRegisters.init (rawTypedStart code))
    steps le_rfl).2.2
  change (rawRegistersAt code steps).hit =
    scanOrbit (rawTypedNext code) (fun s => rawTest code (List.ofFn s))
      steps (rawTypedStart code) at h
  change scanOrbit (rawOrbitSuccessor readGate code) (rawTest code) steps (rawOrbitStart code) =
    true ↔ (rawRegistersAt code steps).hit = true
  have hcompare := scanOrbit_encode (rawTypedNext code) (fun s => rawTest code (List.ofFn s))
    List.ofFn (rawOrbitSuccessor readGate code) (rawTest code)
    (fun s => (rawTypedNext_bits code s).symm) (fun _ => rfl) steps (rawTypedStart code)
  have hstarted := congrArg (scanOrbit (rawOrbitSuccessor readGate code) (rawTest code) steps)
    (rawTypedStart_bits code).symm
  rw [h, hstarted.trans hcompare]

/-- The orbit algorithm advances through a finite trajectory of compact words, ending
with the correct Boolean membership bit. Each intermediate word starts with zero. -/
theorem rawOrbitRound_trace (code : List Bool) :
    ∃ (words : ℕ → List Bool) (last : ℕ) (answer : Bool),
      words 0 = pair [] code ∧
      (∀ i ≤ last, rawOrbitRound (words i) = words (i + 1)) ∧
      (∀ i ≤ last + 1, (words i).length ≤ 4 * code.length + 6) ∧
      (∀ i ≤ last, (words i).head? = some false) ∧
      words (last + 1) = finalWord answer ∧ (code ∈ CircuitOrbit ↔ answer = true) := by
  let last := 2 ^ (rawOrbitStart code).length
  let answer := (rawRegistersAt code last).hit
  refine ⟨rawWords code, last, answer, rfl, fun i hi => (rawWords_step code i hi).symm,
    fun i _ => rawWords_length code i, ?_, ?_, rawFinalCorrect code⟩
  · intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      have live : i < 2 ^ (rawOrbitStart code).length := by unfold last at hi; omega
      rw [rawWords, ite_eq_left live]
      rfl
  · rw [rawWords, ite_eq_right (show ¬ last < 2 ^ (rawOrbitStart code).length from lt_irrefl _)]

/-- The dense circuit orbit language is in PSPACE, using one state and one binary timer. -/
theorem circuitOrbit_mem_PSPACE : CircuitOrbit ∈ PSPACE := by
  refine wordLoop_mem_PSPACE CircuitOrbit rawOrbitRound_mem_FP
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 6) (fun code => ?_)
  obtain ⟨words, last, answer, start, next, fits, active, finish, correct⟩ :=
    rawOrbitRound_trace code
  refine ⟨words, last, answer, start, fun i hi => (next i hi).symm, ?_, ?_, finish, correct⟩
  · intro i hi
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_C]
    exact fits i hi
  · intro i hi
    have head := active (i + 1) hi
    cases eq : words (i + 1) with
    | nil => simp [eq] at head
    | cons b tail =>
      simp only [eq, List.head?_cons, Option.some.injEq] at head
      exact ⟨tail, by rw [head]⟩

end RelativizedClasses.CircuitIteration
