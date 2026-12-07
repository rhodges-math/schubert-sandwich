import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.TestSelCandRegs
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Product.CircuitCorrect
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.Subtract
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.Mux
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.Disjunction
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.WordCapacity
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.WordZero
import SchubertSandwich.AlgebraicAlgorithms.Algebra.DyadicFloorSchedule
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Geometric.NumeratorFrames

/-! # Tests selection, candidate bank: word registers and their operations

The registers of an arm hold integer words (`wordFile q val`). Operands are read from a register,
from a base record word, or are fixed literals (`v · 2 ^ e` and `-2 ^ e`). Each step lemma states
the new register for one arithmetic schedule. -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Registers holding integer words. -/
def wordFile (q : ℕ) (val : ℕ → ℤ) (i b : ℕ) : Bool :=
  if h : b < 2 ^ q then modularBit ((val i : ℤ) : Word q) ⟨b, h⟩ else false

/-- An operand word. -/
inductive Src
  | reg (i : ℕ)
  | base (k : ℕ)
  | baseDen
  | shl (v e : ℕ)
  | negPow (e : ℕ)

/-- The gate reading bit `b` of an operand. -/
def Src.gate (q L : ℕ) : Src → ℕ → AddressedGate
  | .reg i, b => .copy (L + i * 2 ^ q + b)
  | .base k, b => .copy (k * 2 ^ q + b)
  | .baseDen, b => .copy (2 * (2 ^ q * 2 ^ q) + b)
  | .shl v e, b => .constant (decide (e ≤ b) && v.testBit (b - e))
  | .negPow e, b => .constant (decide (e ≤ b))

/-- The integer value of an operand. -/
def Src.value (A : ℕ → ℤ) (D : ℤ) (val : ℕ → ℤ) : Src → ℤ
  | .reg i => val i
  | .base k => A k
  | .baseDen => D
  | .shl v e => ((v * 2 ^ e : ℕ) : ℤ)
  | .negPow e => -(2 ^ e : ℤ)

/-- The operand is available among the first `k` registers. -/
def Src.ok (q k : ℕ) : Src → Prop
  | .reg i => i < k
  | .base j => j < 2 ^ q
  | _ => True

/-- The base record: real coefficient words, then (after the imaginary half) the denominator. -/
def BaseWords (q : ℕ) (base : ℕ → Bool) (A : ℕ → ℤ) (D : ℤ) : Prop :=
  (∀ k < 2 ^ q, ∀ b (hb : b < 2 ^ q), base (k * 2 ^ q + b) = modularBit ((A k : ℤ) : Word q) ⟨b,
    hb⟩) ∧
    ∀ b (hb : b < 2 ^ q), base (2 * (2 ^ q * 2 ^ q) + b) = modularBit ((D : ℤ) : Word q) ⟨b, hb⟩

/-- Record width as a register base. -/
abbrev recordWidth (q : ℕ) : ℕ := 2 * (2 ^ q * 2 ^ q) + 2 ^ q

/-- A valid source gate reads the addressed modular bit of its integer value. -/
theorem Src.gate_eval {q k : ℕ} {base : ℕ → Bool} {A : ℕ → ℤ} {D : ℤ} (hB : BaseWords q base A D)
    (val : ℕ → ℤ) (s : Src) (hs : s.ok q k) (b : ℕ) (hb : b < 2 ^ q) :
    (s.gate q (recordWidth q) b).eval (fileRead (recordWidth q) (2 ^ q) base (wordFile q val) k) =
      modularBit ((s.value A D val : ℤ) : Word q) ⟨b, hb⟩ := by
  have hn : 0 < 2 ^ q := Nat.two_pow_pos q
  have hR : recordWidth q = 2 * (2 ^ q * 2 ^ q) + 2 ^ q := rfl
  cases s with
  | reg i =>
    change fileRead (recordWidth q) (2 ^ q) base (wordFile q val) k (recordWidth q + i * 2
      ^ q + b) = _
    have hi : i < k := hs
    have hlt : recordWidth q + i * 2 ^ q + b < recordWidth q + k * 2 ^ q := by
      have : (i + 1) * 2 ^ q ≤ k * 2 ^ q := Nat.mul_le_mul_right _ hi
      rw [Nat.add_mul] at this; omega
    unfold fileRead
    rw [ite_eq_right (by omega), ite_eq_left hlt]
    have e1 : (recordWidth q + i * 2 ^ q + b - recordWidth q) / 2 ^ q = i := by
      rw [show recordWidth q + i * 2 ^ q + b - recordWidth q = b + 2 ^ q * i by ring_nf; omega,
        Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hb, Nat.zero_add]
    have e2 : (recordWidth q + i * 2 ^ q + b - recordWidth q) % 2 ^ q = b := by
      rw [show recordWidth q + i * 2 ^ q + b - recordWidth q = b + 2 ^ q * i by ring_nf; omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    rw [e1, e2, wordFile, dite_eq_left hb]
    rfl
  | base j =>
    change fileRead (recordWidth q) (2 ^ q) base (wordFile q val) k (j * 2 ^ q + b) = _
    have hj : j < 2 ^ q := hs
    have hlt : j * 2 ^ q + b < recordWidth q := by
      have : (j + 1) * 2 ^ q ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul] at this; omega
    unfold fileRead
    rw [ite_eq_left hlt]
    exact hB.1 j hj b hb
  | baseDen =>
    change fileRead (recordWidth q) (2 ^ q) base (wordFile q val) k (2 * (2 ^ q * 2 ^ q) + b) = _
    unfold fileRead
    rw [ite_eq_left (by omega)]
    exact hB.2 b hb
  | shl v e =>
    change (decide (e ≤ b) && v.testBit (b - e)) = _
    rw [Src.value, Int.cast_natCast, modularBit_natCast]
    exact (Nat.testBit_mul_two_pow v b e).symm
  | negPow e =>
    change decide (e ≤ b) = _
    simp only [Src.value]
    have hz2 : ((2 ^ (2 ^ q) : ℕ) : Word q) = 0 := ZMod.natCast_self _
    by_cases he : e ≤ 2 ^ q
    · have hcast : ((-(2 ^ e : ℤ) : ℤ) : Word q) = (((2 ^ e * (2 ^ (2 ^ q - e) - 1) : ℕ))
        : Word q) := by
        have h1 : (2 ^ e * (2 ^ (2 ^ q - e) - 1) : ℕ) = 2 ^ (2 ^ q) - 2 ^ e := by
          rw [Nat.mul_sub, Nat.mul_one, ← pow_add, Nat.add_sub_cancel' he]
        rw [h1, Nat.cast_sub (Nat.pow_le_pow_right (by decide) he), hz2]
        push_cast
        ring
      rw [hcast, modularBit_natCast, Nat.mul_comm, Nat.testBit_mul_two_pow,
        Nat.testBit_two_pow_sub_one]
      by_cases h : e ≤ b
      · simp only [h, decide_true, Bool.true_and]
        exact (decide_eq_true (by omega)).symm
      · simp [h]
    · have hz : ((-(2 ^ e : ℤ) : ℤ) : Word q) = 0 := by
        have h2 : ((2 ^ e : ℕ) : Word q) = 0 := by
          rw [show 2 ^ e = 2 ^ (2 ^ q) * 2 ^ (e - 2 ^ q) by rw [← pow_add]; congr 1; omega,
            Nat.cast_mul, hz2, zero_mul]
        have h3 : ((-(2 ^ e : ℤ) : ℤ) : Word q) = -((2 ^ e : ℕ) : Word q) := by push_cast; ring
        rw [h3, h2, neg_zero]
      rw [hz]
      simp only [modularBit, ZMod.val_zero, Nat.zero_testBit]
      exact decide_eq_false (by omega)

/-! ## The generic word step -/

/-- An arm state: the base record and the first `k` word registers. -/
abbrev ArmHolds (M : LayerSchedule) (input : Fin M.literalCount → Bool) (q : ℕ) (base : ℕ → Bool)
    (val : ℕ → ℤ) (k : ℕ) : Prop :=
  HoldsFile M input (recordWidth q) (2 ^ q) base (wordFile q val) k

/-- The read function of an arm state. -/
abbrev armRead (q : ℕ) (base : ℕ → Bool) (val : ℕ → ℤ) (k : ℕ) : ℕ → Bool :=
  fileRead (recordWidth q) (2 ^ q) base (wordFile q val) k

/-- Append one word register. -/
abbrev wordStep (M : LayerSchedule) (q k : ℕ) (op : LayerSchedule) (sel route : ℕ → AddressedGate) :
    LayerSchedule :=
  fileStep M (recordWidth q + k * 2 ^ q) (2 ^ q) 1 op sel route

/-- Appending the computed word preserves the register-file interpretation. -/
theorem wordStep_holds {M : LayerSchedule} {input : Fin M.literalCount → Bool} {q : ℕ}
    {base : ℕ → Bool} {val : ℕ → ℤ} {k : ℕ} (hM : ArmHolds M input q base val k)
    (op : LayerSchedule) (sel route : ℕ → AddressedGate)
    (hop : ∀ b (hb : b < 2 ^ q), (sel b).eval
      (op.contents (fun t => (route t.val).eval (armRead q base val k)) op.depth) =
        modularBit ((val k : ℤ) : Word q) ⟨b, hb⟩) :
    ArmHolds (wordStep M q k op sel route) input q base val (k + 1) := by
  apply fileStep_holds hM rfl (Nat.two_pow_pos q)
  intro j hj b hb
  have hj0 : j = 0 := by omega
  subst hj0
  unfold stepValue
  rw [Nat.zero_mul, Nat.zero_add, hop b hb, Nat.add_zero, wordFile, dite_eq_left hb]

/-! ## Binary arithmetic -/

/-- Two operands in carry-input order. -/
def binRoute (q : ℕ) (s1 s2 : Src) (t : ℕ) : AddressedGate :=
  if t < 2 ^ q then s1.gate q (recordWidth q) t else s2.gate q (recordWidth q) (t - 2 ^ q)

/-- The binary operation receives the two source words in order. -/
theorem binRoute_eval {q k : ℕ} {base : ℕ → Bool} {A : ℕ → ℤ} {D : ℤ} (hB : BaseWords q base A D)
    (val : ℕ → ℤ) {s1 s2 : Src} (h1 : s1.ok q k) (h2 : s2.ok q k) (t : Fin (2 * 2 ^ q)) :
    (binRoute q s1 s2 t.val).eval (armRead q base val k) =
      carryInputs (modularBit ((s1.value A D val : ℤ) : Word q))
        (modularBit ((s2.value A D val : ℤ) : Word q)) t := by
  unfold binRoute carryInputs
  by_cases ht : t.val < 2 ^ q
  · rw [ite_eq_left ht, dite_eq_left ht]
    exact Src.gate_eval hB val s1 h1 t.val ht
  · rw [ite_eq_right ht, dite_eq_right ht]
    exact Src.gate_eval hB val s2 h2 (t.val - 2 ^ q) (by omega)

/-- The binary operations used by the arm. -/
inductive BinOp
  | mul
  | add
  | sub

/-- The schedule of a binary operation. -/
abbrev BinOp.schedule (q : ℕ) : BinOp → LayerSchedule
  | .mul => productSchedule q
  | .add => carryAdderSchedule q
  | .sub => wordSubtractSchedule q

/-- Its integer meaning. -/
def BinOp.apply : BinOp → ℤ → ℤ → ℤ
  | .mul => (· * ·)
  | .add => (· + ·)
  | .sub => (· - ·)

/-- A binary modular operation reads two full words. -/
theorem BinOp.schedule_literal (q : ℕ) (o : BinOp) : (o.schedule q).literalCount = 2 * 2 ^ q := by
  cases o <;> rfl

/-- An arithmetic schedule computes the modular bits of the selected operation on its two
integers. -/
theorem BinOp.contents (q : ℕ) (o : BinOp) (x y : ℤ) (b : ℕ) (hb : b < 2 ^ q) :
    (o.schedule q).contents
        (fun t => carryInputs (modularBit (x : Word q)) (modularBit (y : Word q))
          (Fin.cast (o.schedule_literal q) t)) (o.schedule q).depth b =
      modularBit ((o.apply x y : ℤ) : Word q) ⟨b, hb⟩ := by
  cases o with
  | mul =>
    have h := productSchedule_eval (x : Word q) (y : Word q) ⟨b, hb⟩
    rw [LayerSchedule.eval_eq_contents] at h
    refine h.trans ?_
    simp [BinOp.apply]
  | add =>
    have h := carryAdder_modularBit (x : Word q) (y : Word q) ⟨b, hb⟩
    rw [LayerSchedule.eval_eq_contents] at h
    refine h.trans ?_
    simp [BinOp.apply]
  | sub =>
    have h := wordSubtractSchedule_eval (x : Word q) (y : Word q) ⟨b, hb⟩
    rw [LayerSchedule.eval_eq_contents] at h
    refine h.trans ?_
    simp [BinOp.apply]

/-- A binary step: register `k` becomes `s1 ⋆ s2`. -/
abbrev binStep (M : LayerSchedule) (q k : ℕ) (o : BinOp) (s1 s2 : Src) : LayerSchedule :=
  wordStep M q k (o.schedule q) AddressedGate.copy (binRoute q s1 s2)

/-- A binary arithmetic instruction appends its operand result without changing earlier
registers. -/
theorem binStep_holds {M : LayerSchedule} {input : Fin M.literalCount → Bool} {q : ℕ}
    {base : ℕ → Bool} {A : ℕ → ℤ} {D : ℤ} (hB : BaseWords q base A D) {val : ℕ → ℤ} {k : ℕ}
    (hM : ArmHolds M input q base val k) (o : BinOp) {s1 s2 : Src} (h1 : s1.ok q k)
    (h2 : s2.ok q k) (hval : val k = o.apply (s1.value A D val) (s2.value A D val)) :
    ArmHolds (binStep M q k o s1 s2) input q base val (k + 1) := by
  apply wordStep_holds hM
  intro b hb
  have hin : (fun t : Fin (o.schedule q).literalCount =>
      (binRoute q s1 s2 t.val).eval (armRead q base val k)) =
      fun t => carryInputs (modularBit ((s1.value A D val : ℤ) : Word q))
        (modularBit ((s2.value A D val : ℤ) : Word q)) (Fin.cast (o.schedule_literal q) t) := by
    funext t
    exact binRoute_eval hB val h1 h2 (Fin.cast (o.schedule_literal q) t)
  change (o.schedule q).contents _ (o.schedule q).depth b = _
  rw [hin, BinOp.contents q o _ _ b hb, hval]

end RelativizedClasses
