import SchubertSandwich.RelativizedClasses.CircuitIteration.DnfCircuit
import SchubertSandwich.RelativizedClasses.CircuitIteration.RegisterWords
import Complexitylib.Classes.P.NatCodes
import Complexitylib.Classes.P.StringAccess

/-! # Polynomial-time output of dense DNF circuits -/

namespace RelativizedClasses.CircuitIteration

open Complexity Encodings LinearProgramming

/-- The four literal tags are false, true, positive wire and negative wire. -/
def InputBit.tag : InputBit → ℕ
  | .value false => 0
  | .value true => 1
  | .literal false _ => 2
  | .literal true _ => 3

/-- Literal references carry a wire index. -/
def InputBit.index : InputBit → ℕ
  | .value _ => 0
  | .literal _ i => i

/-- A family of signed literals has a polynomial-time unary tag and address. -/
structure InputBitFn (family : List Bool → InputBit) : Prop where
  /-- The operation is polynomial-time. -/
  tag : UnaryFn fun x => (family x).tag
  /-- The address is polynomial-time. -/
  index : UnaryFn fun x => (family x).index

/-- Constant values may depend on a polynomial-time predicate. -/
theorem InputBitFn.value {B : List Bool → Bool} (h : FPPred fun x => B x = true) :
    InputBitFn (fun x => .value (B x)) := by
  refine ⟨(UnaryFn.ite h (UnaryFn.const 1) (UnaryFn.const 0)).of_eq ?_, UnaryFn.const 0⟩
  intro x
  cases B x <;> simp [InputBit.tag]

/-- The sign and the address of a literal are separate polynomial-time fields. -/
theorem InputBitFn.literal {B : List Bool → Bool} {I : List Bool → ℕ}
    (hb : FPPred (fun x => B x = true)) (hi : UnaryFn I) :
    InputBitFn (fun x => .literal (B x) (I x)) := by
  refine ⟨(UnaryFn.ite hb (UnaryFn.const 3) (UnaryFn.const 2)).of_eq ?_, hi⟩
  intro x
  cases B x <;> simp [InputBit.tag]

/-- Select between families with a polynomial-time branch test. -/
theorem InputBitFn.ite {P : List Bool → Prop} [DecidablePred P]
    {F G : List Bool → InputBit} (h : FPPred P) (hF : InputBitFn F) (hG : InputBitFn G) :
    InputBitFn (fun x => if P x then F x else G x) := by
  refine ⟨(UnaryFn.ite h hF.tag hG.tag).of_eq ?_,
    (UnaryFn.ite h hF.index hG.index).of_eq ?_⟩ <;>
    intro x <;> by_cases hx : P x <;> simp [hx]

private theorem dnfLiteralWire_unary {N : List Bool → ℕ} {B : List Bool → InputBit}
    (hN : UnaryFn N) (hB : InputBitFn B) :
    UnaryFn (fun x => dnfLiteralWire (N x) (B x)) := by
  let zero := (UnaryFn.const 2).mul hN
  let sign := UnaryFn.ite (FPPred.eq hB.tag (UnaryFn.const 3)) hN (UnaryFn.const 0)
  refine (UnaryFn.ite (FPPred.lt hB.tag (UnaryFn.const 2)) (zero.add hB.tag)
    (UnaryFn.ite (FPPred.lt hB.index hN) (sign.add hB.index) zero)).of_eq ?_
  intro x
  cases B x with
  | value b => cases b <;> simp [dnfLiteralWire, InputBit.tag]
  | literal negative i =>
    cases negative <;> simp [dnfLiteralWire, InputBit.tag, InputBit.index]

/-- The DNF circuit width is polynomial-time from the input and term counts. -/
theorem dnfWidth_unary {N R : List Bool → ℕ} (hN : UnaryFn N) (hR : UnaryFn R) :
    UnaryFn (fun x => dnfWidth (N x) (R x)) :=
  (((UnaryFn.const 2).mul hN).add (UnaryFn.const 2)).add (hN.mul hR)

private theorem dnfTermWire_unary {N R P T : List Bool → ℕ}
    (hN : UnaryFn N) (hR : UnaryFn R) (hP : UnaryFn P) (hT : UnaryFn T) :
    UnaryFn (fun x => dnfTermWire (N x) (R x) (P x) (T x)) :=
  (((UnaryFn.const 2).mul hN).add (UnaryFn.const 2)).add ((hP.mul hR).add hT)

private def clipped (n rows index : ℕ) : ℕ := min index (dnfWidth n rows - 1)

private theorem clipped_unary {N R I : List Bool → ℕ}
    (hN : UnaryFn N) (hR : UnaryFn R) (hI : UnaryFn I) :
    UnaryFn (fun x => clipped (N x) (R x) (I x)) :=
  hI.min ((dnfWidth_unary hN hR).sub (UnaryFn.const 1))

/-- Write one canonical gate using numeric arithmetic on the layer and wire indices. -/
def encodedDnfGate (n rows slots : ℕ) (lit : ℕ → ℕ → ℕ → InputBit)
    (layer i : ℕ) : List Bool :=
  let keep := [false, true, false] ++ i.bits
  if layer = 0 then
    if i < n then keep
    else if i < 2 * n then [false, true, true] ++ (clipped n rows (i - n)).bits
    else [false, false, decide (i ≠ 2 * n)]
  else if layer ≤ slots then
    if i < dnfScratchBase n then keep
    else
      let offset := i - dnfScratchBase n
      let ref := lit (offset / rows) (offset % rows) (layer - 1)
      [true, false, false] ++ pair i.bits (clipped n rows (dnfLiteralWire n ref)).bits
  else if layer = slots + 1 then
    if i < n then [false, false, false] else keep
  else
    if i < n then [true, false, true] ++ pair i.bits
        (clipped n rows (dnfTermWire n rows i (layer - (slots + 2)))).bits
    else keep

/-- The arithmetic gate writer agrees with the typed circuit gate. -/
theorem encodedDnfGate_code (n rows slots : ℕ) (lit : ℕ → ℕ → ℕ → InputBit)
    (layer : ℕ) (i : Fin (dnfWidth n rows)) :
    encodedDnfGate n rows slots lit layer i.val = (dnfGate n rows slots lit layer i).code := by
  dsimp only [encodedDnfGate, dnfGate]
  split <;> split <;>
    first | rfl | (split <;> first | rfl | (split <;> rfl))

/-- Each canonical DNF gate is a polynomial-time function of its arithmetic addresses. -/
theorem encodedDnfGate_mem_FP {N R K L W : List Bool → ℕ}
    {Lit : List Bool → ℕ → ℕ → ℕ → InputBit}
    (hN : UnaryFn N) (hR : UnaryFn R) (hK : UnaryFn K) (hL : UnaryFn L) (hW : UnaryFn W)
    (hLit : ∀ {P T S : List Bool → ℕ}, UnaryFn P → UnaryFn T → UnaryFn S →
      InputBitFn (fun x => Lit x (P x) (T x) (S x))) :
    (fun x => encodedDnfGate (N x) (R x) (K x) (Lit x) (L x) (W x)) ∈ FP := by
  let twice := (UnaryFn.const 2).mul hN
  let base := twice.add (UnaryFn.const 2)
  let offset := hW.sub base
  have hkeep := Cobham.appendFn_mem_FP (constFn_mem_FP [false, true, false]) (bits_mem_FP hW)
  have hn := FPPred.lt hW hN
  have hh := FPPred.lt hW twice
  have hno := (FPPred.eq hW twice).not
  have hneg := Cobham.appendFn_mem_FP (constFn_mem_FP [false, true, true])
    (bits_mem_FP (clipped_unary hN hR (hW.sub hN)))
  have hconst := Cobham.appendFn_mem_FP (constFn_mem_FP [false, false]) hno.flag_mem_FP
  have hinitial := FPPred.ite_mem_FP hn hkeep (FPPred.ite_mem_FP hh hneg hconst)
  have hsource := hLit (offset.div hR) (offset.mod hR) (hL.sub (UnaryFn.const 1))
  have hconj := Cobham.appendFn_mem_FP (constFn_mem_FP [true, false, false])
    (mem_FP_pair (bits_mem_FP hW)
      (bits_mem_FP (clipped_unary hN hR (dnfLiteralWire_unary hN hsource))))
  have hterm := dnfTermWire_unary hN hR hW (hL.sub (hK.add (UnaryFn.const 2)))
  have hdisj := Cobham.appendFn_mem_FP (constFn_mem_FP [true, false, true])
    (mem_FP_pair (bits_mem_FP hW) (bits_mem_FP (clipped_unary hN hR hterm)))
  exact FPPred.ite_mem_FP (FPPred.eq hL (UnaryFn.const 0)) hinitial
    (FPPred.ite_mem_FP (FPPred.le hL hK)
      (FPPred.ite_mem_FP (FPPred.lt hW base) hkeep hconj)
      (FPPred.ite_mem_FP (FPPred.eq hL (hK.add (UnaryFn.const 1)))
        (FPPred.ite_mem_FP hn (constFn_mem_FP [false, false, false]) hkeep)
        (FPPred.ite_mem_FP hn hdisj hkeep)))

end RelativizedClasses.CircuitIteration
