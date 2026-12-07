import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelCandRoot

/-! # Tests selection, candidate bank: register programs

An arm is a list of instructions run on the register file. Each instruction appends one register
(six for the root step); its specification is the hypothesis of the matching step lemma. -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- A selector bit: the sign of a register, or bit `0` of a register. -/
inductive Flag
  | top (i : ℕ)
  | bit0 (i : ℕ)

/-- The gate reading a selector. -/
def Flag.gate (q : ℕ) : Flag → AddressedGate
  | .top i => (Src.reg i).gate q (recordWidth q) (2 ^ q - 1)
  | .bit0 i => (Src.reg i).gate q (recordWidth q) 0

/-- The register of a selector. -/
def Flag.reg : Flag → ℕ
  | .top i => i
  | .bit0 i => i

/-- The meaning of a selector. -/
def Flag.sem (val : ℕ → ℤ) : Flag → Prop
  | .top i => val i < 0
  | .bit0 i => val i = 1

/-- Evaluate the comparison flag on its integer registers. -/
instance (val : ℕ → ℤ) (f : Flag) : Decidable (f.sem val) := by
  cases f <;> unfold Flag.sem <;> infer_instance

/-- The range condition under which the selector reads its meaning. -/
def Flag.Fits (q : ℕ) (val : ℕ → ℤ) : Flag → Prop
  | .top i => signedWordFits (2 ^ q) (val i)
  | .bit0 i => val i = 0 ∨ val i = 1

/-- A fitting flag operand makes its gate evaluate the corresponding arithmetic predicate. -/
theorem Flag.gate_eval {q k : ℕ} {base : ℕ → Bool} {A : ℕ → ℤ} {D : ℤ} (hB : BaseWords q base A D)
    (val : ℕ → ℤ) (f : Flag) (hk : f.reg < k) (hf : f.Fits q val) :
    (f.gate q).eval (armRead q base val k) = decide (f.sem val) := by
  have hn : 0 < 2 ^ q := Nat.two_pow_pos q
  cases f with
  | top i =>
    have h := Src.gate_eval (k := k) hB val (.reg i) hk (2 ^ q - 1) (by omega)
    refine h.trans ?_
    exact modularBit_sign_width hn hf
  | bit0 i =>
    have h := Src.gate_eval (k := k) hB val (.reg i) hk 0 hn
    refine h.trans ?_
    change modularBit ((val i : ℤ) : Word q) ⟨0, hn⟩ = decide (val i = 1)
    rcases hf with h0 | h1
    · rw [h0]
      simp [modularBit]
    · rw [h1, Int.cast_one, modularBit_one]
      simp

/-- One instruction. -/
inductive Instr
  | root (d j Ep Em : ℕ)
  | bin (o : BinOp) (s1 s2 : Src)
  | mux (f : Flag) (s1 s2 : Src)
  | nz (s : Src)
  | floor (width precision : ℕ) (s1 s2 : Src)
  | eval (d c : ℕ) (s : Src)
  | gate (g : ℕ → AddressedGate)

/-- Registers appended by an instruction. -/
def Instr.size : Instr → ℕ
  | .root .. => 6
  | _ => 1

/-- The schedule of one instruction appending at register `k`. -/
def Instr.step (M : LayerSchedule) (q k : ℕ) : Instr → LayerSchedule
  | .root d j Ep Em => rootStep M q k d j Ep Em
  | .bin o s1 s2 => binStep M q k o s1 s2
  | .mux f s1 s2 => muxStep M q k (f.gate q) s1 s2
  | .nz s => nonzeroStep M q k s
  | .floor w p s1 s2 => floorStep M q k w p s1 s2
  | .eval d c s => evalStep M q k d c s
  | .gate g => gateStep M q k g

/-- Executing one instruction preserves the original input count. -/
theorem Instr.step_literalCount (M : LayerSchedule) (q k : ℕ) (ι : Instr) :
    (ι.step M q k).literalCount = M.literalCount := by
  cases ι <;> rfl

/-- Run a program. -/
def runProg (q : ℕ) : List Instr → LayerSchedule → ℕ → LayerSchedule
  | [], M, _ => M
  | ι :: rest, M, k => runProg q rest (ι.step M q k) (k + ι.size)

/-- Executing a finite instruction list preserves the original input count. -/
theorem runProg_literalCount (q : ℕ) :
    ∀ (prog : List Instr) (M : LayerSchedule) (k : ℕ), (runProg q prog M k).literalCount
      = M.literalCount
  | [], _, _ => rfl
  | ι :: rest, M, k => (runProg_literalCount q rest _ _).trans (Instr.step_literalCount M q k ι)

/-- Registers appended by a program. -/
def progSize : List Instr → ℕ
  | [] => 0
  | ι :: rest => ι.size + progSize rest

/-- The hypothesis of the step lemma of an instruction appending at register `k`. -/
def Instr.Spec (q : ℕ) (base : ℕ → Bool) (A : ℕ → ℤ) (D : ℤ) (rec : GaussianScaledPolynomial)
    (val : ℕ → ℤ) (k : ℕ) : Instr → Prop
  | .root d j Ep Em =>
      2 ≤ q ∧ d < taylorBankHalf q ∧ rec.numerator.natDegree ≤ d ∧ 2 * d + 2 ≤ 2 ^ q ∧ j + 1 ≤ d ∧
      (shiftComp rec d Ep Em false).natDegree = d ∧ (shiftComp rec d Ep Em true).natDegree = d - 1 ∧
      (∀ i, signedWordFits (2 ^ q)
        (integerRemainderFrame (shiftComp rec d Ep Em false) (shiftComp rec d Ep Em true) i
          (2 * d)).det) ∧
      val k = (if (integerRemainderFrame (shiftComp rec d Ep Em false) (shiftComp rec d Ep Em true)
        j (2 * d)).det ≠ 0 then 1 else 0) ∧
      val (k + 1) = (if j = 0 then 0 else (integerRemainderNumerator (shiftComp rec d Ep Em false)
        (shiftComp rec d Ep Em true) j (2 * d)).coeff (j - 1)) ∧
      val (k + 2) = (integerRemainderNumerator (shiftComp rec d Ep Em false)
        (shiftComp rec d Ep Em true) j (2 * d)).coeff j ∧
      val (k + 3) = (if j + 1 = d then 1 else
        if (integerRemainderFrame (shiftComp rec d Ep Em false) (shiftComp rec d Ep Em true)
          (j + 1) (2 * d)).det ≠ 0 then 1 else 0) ∧
      val (k + 4) = (if j + 1 = d then (shiftComp rec d Ep Em false).coeff (d - 1) else
        (integerRemainderNumerator (shiftComp rec d Ep Em false) (shiftComp rec d Ep Em true)
          (j + 1) (2 * d)).coeff j) ∧
      val (k + 5) = (if j + 1 = d then (shiftComp rec d Ep Em false).coeff d else
        (integerRemainderNumerator (shiftComp rec d Ep Em false) (shiftComp rec d Ep Em true)
          (j + 1) (2 * d)).coeff (j + 1))
  | .bin o s1 s2 => s1.ok q k ∧ s2.ok q k ∧ val k = o.apply (s1.value A D val) (s2.value A D val)
  | .mux f s1 s2 => f.reg < k ∧ f.Fits q val ∧ s1.ok q k ∧ s2.ok q k ∧
      val k = if f.sem val then s1.value A D val else s2.value A D val
  | .nz s => s.ok q k ∧ signedWordFits (2 ^ q) (s.value A D val) ∧
      val k = if s.value A D val ≠ 0 then 1 else 0
  | .floor width precision s1 s2 => s1.ok q k ∧ s2.ok q k ∧
      fixedScaleDivisionCapacity (width + 1) width < 2 ^ q ∧ 0 < s2.value A D val ∧
      s2.value A D val ≤ 2 ^ width ∧ |s1.value A D val| ≤ 2 ^ (width - precision) ∧
      precision ≤ width ∧
      val k = ⌊(2 : ℚ) ^ precision * ((s1.value A D val : ℚ) / (s2.value A D val : ℚ))⌋
  | .eval d c s => s.ok q k ∧ 2 ≤ q ∧ d < taylorBankHalf q ∧ rec.numerator.natDegree ≤ d ∧
      val k = evalNumer rec d c (s.value A D val)
  | .gate g => ∀ b (hb : b < 2 ^ q), (g b).eval (armRead q base val k) =
      modularBit ((val k : ℤ) : Word q) ⟨b, hb⟩

/-- Specifications along a program. -/
def ProgSpec (q : ℕ) (base : ℕ → Bool) (A : ℕ → ℤ) (D : ℤ) (rec : GaussianScaledPolynomial)
    (val : ℕ → ℤ) : List Instr → ℕ → Prop
  | [], _ => True
  | ι :: rest, k => ι.Spec q base A D rec val k ∧ ProgSpec q base A D rec val rest (k + ι.size)

/-- If an instruction satisfies its arithmetic specification, its execution maintains file
correctness. -/
theorem Instr.step_holds {M : LayerSchedule} {input : Fin M.literalCount → Bool} {q : ℕ}
    {base : ℕ → Bool} {A : ℕ → ℤ} {D : ℤ} (hB : BaseWords q base A D) {rec
      : GaussianScaledPolynomial}
    (hrec : BaseRecord q base rec) {val : ℕ → ℤ} {k : ℕ} (hM : ArmHolds M input q base val k)
    (ι : Instr) (h : ι.Spec q base A D rec val k) :
    ArmHolds (ι.step M q k) (input ∘ Fin.cast (Instr.step_literalCount M q k ι)) q base val
      (k + ι.size) := by
  cases ι with
  | root d j Ep Em =>
    obtain ⟨hq, hd, hdeg, hsize, hj, hU, hV, hfit, h0, h1, h2, h3, h4, h5⟩ := h
    exact rootStep_holds hB hrec hM hq hd hdeg hsize hj hU hV hfit h0 h1 h2 h3 h4 h5
  | bin o s1 s2 =>
    obtain ⟨h1, h2, hv⟩ := h
    exact binStep_holds hB hM o h1 h2 hv
  | mux f s1 s2 =>
    obtain ⟨hk, hf, h1, h2, hv⟩ := h
    refine muxStep_holds hB hM (f.gate q) h1 h2 ?_
    rw [Flag.gate_eval hB val f hk hf, hv]
    by_cases hs : f.sem val
    · rw [ite_eq_left hs, decide_eq_true hs]
      rfl
    · rw [ite_eq_right hs, decide_eq_false hs]
      rfl
  | nz s =>
    obtain ⟨hs, hf, hv⟩ := h
    exact nonzeroStep_holds hB hM hs hf hv
  | floor width precision s1 s2 =>
    obtain ⟨h1, h2, hw, hd, hdb, hnb, hp, hv⟩ := h
    exact floorStep_holds hB hM width precision h1 h2 hw hd hdb hnb hp hv
  | eval d c s =>
    obtain ⟨hs, hq, hd, hdeg, hv⟩ := h
    exact evalStep_holds hB hrec hM c hs hq hd hdeg hv
  | gate g =>
    exact gateStep_holds hM g h

/-- A finite program satisfying its instruction specifications computes the intended register
file. -/
theorem runProg_holds {q : ℕ} {base : ℕ → Bool} {A : ℕ → ℤ} {D : ℤ} (hB : BaseWords q base A D)
    {rec : GaussianScaledPolynomial} (hrec : BaseRecord q base rec) {val : ℕ → ℤ} :
    ∀ (prog : List Instr) (M : LayerSchedule) (input : Fin M.literalCount → Bool) (k : ℕ),
      ArmHolds M input q base val k → ProgSpec q base A D rec val prog k →
      ArmHolds (runProg q prog M k) (input ∘ Fin.cast (runProg_literalCount q prog M k)) q base val
        (k + progSize prog)
  | [], M, input, k, hM, _ => hM
  | ι :: rest, M, input, k, hM, ⟨h, hrest⟩ => by
    have h1 := Instr.step_holds hB hrec hM ι h
    have h2 := runProg_holds hB hrec rest _ _ _ h1 hrest
    rw [progSize, ← Nat.add_assoc]
    exact h2

end RelativizedClasses
