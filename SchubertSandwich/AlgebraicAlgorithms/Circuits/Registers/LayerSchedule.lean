import SchubertSandwich.RelativizedClasses.IndexedParallel

/-! # Layer schedules with natural wire addresses -/

namespace RelativizedClasses

/-- Gates with natural operands, read as zero outside the register array. -/
inductive AddressedGate
  | constant (value : Bool)
  | copy (source : ℕ)
  | neg (source : ℕ)
  | conj (left right : ℕ)
  | disj (left right : ℕ)

/-- Restrict a naturally addressed gate to the finite array of wires. -/
def AddressedGate.restrict (width : ℕ) : AddressedGate → ParallelBitGate width
  | .constant b => .constant b
  | .copy i => if h : i < width then .copy ⟨i, h⟩ else .constant false
  | .neg i => if h : i < width then .neg ⟨i, h⟩ else .constant true
  | .conj i j =>
    if hi : i < width then
      if hj : j < width then .conj ⟨i, hi⟩ ⟨j, hj⟩ else .constant false
    else .constant false
  | .disj i j =>
    if hi : i < width then
      if hj : j < width then .disj ⟨i, hi⟩ ⟨j, hj⟩ else .copy ⟨i, hi⟩
    else if hj : j < width then .copy ⟨j, hj⟩ else .constant false

/-- Evaluation of a gate with a natural-address read function. -/
def AddressedGate.eval (read : ℕ → Bool) : AddressedGate → Bool
  | .constant b => b
  | .copy i => read i
  | .neg i => !(read i)
  | .conj i j => read i && read j
  | .disj i j => read i || read j

/-- Evaluation after restriction agrees with evaluation using zero extension. -/
theorem AddressedGate.eval_restrict {width : ℕ} (prior : Fin width → Bool) (gate : AddressedGate) :
    (gate.restrict width).eval prior =
      gate.eval (fun i => if h : i < width then prior ⟨i, h⟩ else false) := by
  cases gate with
  | constant b => rfl
  | copy i => by_cases hi : i < width <;> simp [restrict, hi, ParallelBitGate.eval, eval]
  | neg i => by_cases hi : i < width <;> simp [restrict, hi, ParallelBitGate.eval, eval]
  | conj i j =>
    by_cases hi : i < width <;> by_cases hj : j < width <;>
      simp [restrict, hi, hj, ParallelBitGate.eval, eval]
  | disj i j =>
    by_cases hi : i < width <;> by_cases hj : j < width <;>
      simp [restrict, hi, hj, ParallelBitGate.eval, eval]

/-- A schedule of naturally addressed layers, with initial and final prefixes. -/
structure LayerSchedule where
  /-- Shared wire array length. -/
  width : ℕ
  /-- Number of layers after the initial literal layer. -/
  depth : ℕ
  /-- Initial input bit count. -/
  literalCount : ℕ
  /-- Final output bit count. -/
  resultCount : ℕ
  /-- The input occupies a prefix of the register array. -/
  literalCount_le : literalCount ≤ width
  /-- The output occupies a prefix of the register array. -/
  resultCount_le : resultCount ≤ width
  /-- The gate at each layer and wire. -/
  gate : ℕ → ℕ → AddressedGate

/-- Bound the scheduled gate addresses using the shared wire array length. -/
abbrev LayerSchedule.circuit (s : LayerSchedule) : ParallelBitCircuit where
  literalCount := s.literalCount
  resultCount := s.resultCount
  depth := s.depth
  width := s.width
  literalCount_le := s.literalCount_le
  resultCount_le := s.resultCount_le
  gate layer wire := (s.gate layer.val wire.val).restrict s.width

/-- The scheduled layers on natural addresses, keeping outside wires at zero. -/
def LayerSchedule.contents (s : LayerSchedule) (input : Fin s.literalCount → Bool) : ℕ → ℕ → Bool
  | 0, i => if h : i < s.literalCount then input ⟨i, h⟩ else false
  | step + 1, i =>
    if step < s.depth ∧ i < s.width then (s.gate step i).eval (s.contents input step) else false

private theorem LayerSchedule.contents_outside (s : LayerSchedule) (input : Fin s.literalCount
    → Bool)
    (step i : ℕ) (hi : ¬ i < s.width) : s.contents input step i = false := by
  cases step with
  | zero => simp [contents, show ¬ i < s.literalCount from fun h => hi (h.trans_le
    s.literalCount_le)]
  | succ step => simp [contents, hi]

/-- The finite circuit follows the natural-address schedule at every layer. -/
theorem LayerSchedule.layer_eq_contents (s : LayerSchedule) (input : Fin s.literalCount → Bool)
    (step : ℕ) (i : Fin s.width) : s.circuit.layer input step i = s.contents input step i.val := by
  induction step generalizing i with
  | zero => rfl
  | succ step ih =>
    by_cases hs : step < s.depth
    · rw [ParallelBitCircuit.layer.eq_def]
      change (if step < s.depth then ((s.gate step i.val).restrict s.width).eval
        (s.circuit.layer input step) else false) = _
      rw [ite_eq_left hs, AddressedGate.eval_restrict]
      simp only [contents, hs, i.isLt, and_self, ite_true]
      congr 1
      funext j
      by_cases hj : j < s.width
      · exact (dite_eq_left hj).trans (ih ⟨j, hj⟩)
      · rw [dite_eq_right hj, s.contents_outside input step j hj]
    · simp [ParallelBitCircuit.layer.eq_def, circuit, contents, hs]

/-- The output is the result prefix in the last scheduled layer. -/
theorem LayerSchedule.eval_eq_contents (s : LayerSchedule) (input : Fin s.literalCount → Bool)
    (i : Fin s.resultCount) : s.circuit.eval input i = s.contents input s.depth i.val :=
  s.layer_eq_contents input s.depth (Fin.castLE s.resultCount_le i)

end RelativizedClasses
