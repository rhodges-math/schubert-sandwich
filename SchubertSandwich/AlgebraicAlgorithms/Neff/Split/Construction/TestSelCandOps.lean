import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.WordArithmetic

/-! # Selection, zero tests, and rounding of candidate words -/

namespace RelativizedClasses

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

open Complexity PolynomialSystems

/-! ## Selection -/

/-- The selector bit, then the true and false operands. -/
def muxRoute (q : ℕ) (flag : AddressedGate) (s1 s2 : Src) (t : ℕ) : AddressedGate :=
  if t = 0 then flag
  else if t - 1 < 2 ^ q then s1.gate q (recordWidth q) (t - 1)
  else s2.gate q (recordWidth q) (t - 1 - 2 ^ q)

/-- A selection step: register `k` becomes `if flag then s1 else s2`. -/
abbrev muxStep (M : LayerSchedule) (q k : ℕ) (flag : AddressedGate) (s1 s2 : Src) : LayerSchedule :=
  wordStep M q k (wordMuxSchedule (2 ^ q)) AddressedGate.copy (muxRoute q flag s1 s2)

/-- The multiplexer appends whichever source word is selected by its Boolean gate. -/
theorem muxStep_holds {M : LayerSchedule} {input : Fin M.literalCount → Bool} {q : ℕ}
    {base : ℕ → Bool} {A : ℕ → ℤ} {D : ℤ} (hB : BaseWords q base A D) {val : ℕ → ℤ} {k : ℕ}
    (hM : ArmHolds M input q base val k) (flag : AddressedGate) {s1 s2 : Src} (h1 : s1.ok q k)
    (h2 : s2.ok q k)
    (hval : val k = if flag.eval (armRead q base val k) then s1.value A D val else s2.value
      A D val) :
    ArmHolds (muxStep M q k flag s1 s2) input q base val (k + 1) := by
  apply wordStep_holds hM
  intro b hb
  have hin : (fun t : Fin (wordMuxSchedule (2 ^ q)).literalCount =>
      (muxRoute q flag s1 s2 t.val).eval (armRead q base val k)) =
      wordMuxInputs (flag.eval (armRead q base val k))
        (modularBit ((s1.value A D val : ℤ) : Word q)) (modularBit ((s2.value A D val : ℤ)
          : Word q)) := by
    funext t
    unfold muxRoute wordMuxInputs
    by_cases t0 : t.val = 0
    · rw [ite_eq_left t0, dite_eq_left t0]
    · rw [ite_eq_right t0, dite_eq_right t0]
      by_cases t1 : t.val - 1 < 2 ^ q
      · rw [ite_eq_left t1, dite_eq_left t1]
        exact Src.gate_eval hB val s1 h1 _ t1
      · rw [ite_eq_right t1, dite_eq_right t1]
        exact Src.gate_eval hB val s2 h2 _ (by
          have := t.isLt; change t.val < 1 + 2 * 2 ^ q at this; omega)
  change (wordMuxSchedule (2 ^ q)).contents _ (wordMuxSchedule (2 ^ q)).depth b = _
  rw [hin]
  have h := wordMuxSchedule_eval (flag.eval (armRead q base val k))
    (modularBit ((s1.value A D val : ℤ) : Word q)) (modularBit ((s2.value A D val : ℤ) : Word q))
    ⟨b, hb⟩
  rw [LayerSchedule.eval_eq_contents] at h
  refine h.trans ?_
  rw [hval]
  split_ifs <;> rfl

/-! ## Zero tests and single gates -/

/-- Bit `0` only. -/
def flagSel (b : ℕ) : AddressedGate := if b = 0 then .copy 0 else .constant false

/-- An integer flag uses its low bit and has every higher bit clear. -/
theorem wordFile_flag (q : ℕ) (p : Prop) [Decidable p] (b : ℕ) (hb : b < 2 ^ q) :
    modularBit (((if p then 1 else 0 : ℤ) : ℤ) : Word q) ⟨b, hb⟩ = (decide (b = 0) &&
      decide p) := by
  by_cases hp : p
  · rw [ite_eq_left hp, Int.cast_one, modularBit_one]
    simp only [hp, decide_true, Bool.and_true]
  · rw [ite_eq_right hp]
    simp [modularBit, hp]

/-- A zero test: register `k` becomes `1` if the operand is nonzero, else `0`. -/
abbrev nonzeroStep (M : LayerSchedule) (q k : ℕ) (s : Src) : LayerSchedule :=
  wordStep M q k (balancedDisjunction q) flagSel (fun t => s.gate q (recordWidth q) t)

/-- A fitting word is tested for nonzero and its Boolean result stored at the next register. -/
theorem nonzeroStep_holds {M : LayerSchedule} {input : Fin M.literalCount → Bool} {q : ℕ}
    {base : ℕ → Bool} {A : ℕ → ℤ} {D : ℤ} (hB : BaseWords q base A D) {val : ℕ → ℤ} {k : ℕ}
    (hM : ArmHolds M input q base val k) {s : Src} (hs : s.ok q k)
    (hfit : signedWordFits (2 ^ q) (s.value A D val))
    (hval : val k = if s.value A D val ≠ 0 then 1 else 0) :
    ArmHolds (nonzeroStep M q k s) input q base val (k + 1) := by
  apply wordStep_holds hM
  intro b hb
  have hin : (fun t : Fin (balancedDisjunction q).literalCount =>
      (s.gate q (recordWidth q) t.val).eval (armRead q base val k)) =
      modularBit ((s.value A D val : ℤ) : Word q) := by
    funext t
    exact Src.gate_eval hB val s hs t.val t.isLt
  rw [hval, wordFile_flag]
  unfold flagSel
  by_cases b0 : b = 0
  · rw [ite_eq_left b0, AddressedGate.eval]
    subst b0
    change (balancedDisjunction q).contents _ (balancedDisjunction q).depth 0 = _
    rw [hin]
    have h := balancedDisjunction_eval (q := q) (modularBit ((s.value A D val : ℤ) : Word q))
    rw [LayerSchedule.eval_eq_contents] at h
    refine h.trans ?_
    simp only [decide_true, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact exists_modularBit_intCast_iff (Nat.two_pow_pos q) hfit
  · rw [ite_eq_right b0, AddressedGate.eval]
    simp [b0]

/-- A gate step: bit `b` of register `k` is the gate `g b` on the state. -/
abbrev gateStep (M : LayerSchedule) (q k : ℕ) (g : ℕ → AddressedGate) : LayerSchedule :=
  wordStep M q k (bitSource (2 ^ q)) AddressedGate.copy g

/-- Writing the addressed gate bits appends the corresponding word to the register file. -/
theorem gateStep_holds {M : LayerSchedule} {input : Fin M.literalCount → Bool} {q : ℕ}
    {base : ℕ → Bool} {val : ℕ → ℤ} {k : ℕ} (hM : ArmHolds M input q base val k)
    (g : ℕ → AddressedGate)
    (hg : ∀ b (hb : b < 2 ^ q), (g b).eval (armRead q base val k) =
      modularBit ((val k : ℤ) : Word q) ⟨b, hb⟩) :
    ArmHolds (gateStep M q k g) input q base val (k + 1) := by
  apply wordStep_holds hM
  intro b hb
  rw [AddressedGate.eval]
  exact (bitSource_contents (width := 2 ^ q)
    (fun t => (g t.val).eval (armRead q base val k)) ⟨b, hb⟩).trans (hg b hb)

/-! ## Rounding -/

/-- A floor step: register `k` becomes `⌊2 ^ precision · s1 / s2⌋`. -/
abbrev floorStep (M : LayerSchedule) (q k width precision : ℕ) (s1 s2 : Src) : LayerSchedule :=
  wordStep M q k (scaledFloorSchedule q width precision) AddressedGate.copy (binRoute q s1 s2)

/-- The floor instruction writes the scaled integer quotient under the fixed division bounds. -/
theorem floorStep_holds {M : LayerSchedule} {input : Fin M.literalCount → Bool} {q : ℕ}
    {base : ℕ → Bool} {A : ℕ → ℤ} {D : ℤ} (hB : BaseWords q base A D) {val : ℕ → ℤ} {k : ℕ}
    (hM : ArmHolds M input q base val k) (width precision : ℕ) {s1 s2 : Src} (h1 : s1.ok q k)
    (h2 : s2.ok q k) (hwidth : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q)
    (hden : 0 < s2.value A D val) (hdenBits : s2.value A D val ≤ 2 ^ width)
    (hnumBits : |s1.value A D val| ≤ 2 ^ (width - precision)) (hprecision : precision ≤ width)
    (hval : val k = ⌊(2 : ℚ) ^ precision * ((s1.value A D val : ℚ) / (s2.value A D val : ℚ))⌋) :
    ArmHolds (floorStep M q k width precision s1 s2) input q base val (k + 1) := by
  apply wordStep_holds hM
  intro b hb
  obtain ⟨den, hden'⟩ : ∃ den : ℕ, s2.value A D val = den := ⟨(s2.value A D val).toNat, by omega⟩
  have hin : (fun t : Fin (scaledFloorSchedule q width precision).literalCount =>
      (binRoute q s1 s2 t.val).eval (armRead q base val k)) =
      carryInputs (modularBit ((s1.value A D val : ℤ) : Word q)) (modularBit ((den : ℕ)
        : Word q)) := by
    funext t
    rw [binRoute_eval hB val h1 h2 t, hden', Int.cast_natCast]
  change (scaledFloorSchedule q width precision).contents _ (scaledFloorSchedule q width
    precision).depth b = _
  rw [hin]
  have h := scaledFloorSchedule_eval hwidth (s1.value A D val) den (by omega)
    (by have := hdenBits; rw [hden'] at this; exact_mod_cast this)
    (by have : |((s1.value A D val : ℤ) : ℝ)| = ((|s1.value A D val| : ℤ) : ℝ) := by push_cast; rfl
        rw [this]; exact_mod_cast hnumBits)
    hprecision ⟨b, hb⟩
  rw [LayerSchedule.eval_eq_contents] at h
  refine h.trans ?_
  rw [hval, hden']
  push_cast
  rfl

end RelativizedClasses
