import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.NatDivision
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelBlocks

/-! # Compositional connection descriptions for Boolean gates -/

namespace RelativizedClasses

open Complexity

/-- A gate is specified using polynomial-time compact operand calculations
and tests on the current address packet. -/
inductive DirectoryGate : (List Bool → AddressedGate) → Prop
  | literal {b : List Bool → Bool} :
      FPPred (fun x => b x = true) → DirectoryGate (fun x => .constant (b x))
  | copy {i : List Bool → ℕ} :
      DirectoryNat i → DirectoryGate (fun x => .copy (i x))
  | neg {i : List Bool → ℕ} :
      DirectoryNat i → DirectoryGate (fun x => .neg (i x))
  | conj {i j : List Bool → ℕ} :
      DirectoryNat i → DirectoryNat j → DirectoryGate (fun x => .conj (i x) (j x))
  | disj {i j : List Bool → ℕ} :
      DirectoryNat i → DirectoryNat j → DirectoryGate (fun x => .disj (i x) (j x))
  | branch {p : List Bool → Prop} [DecidablePred p] {f g : List Bool → AddressedGate} :
      FPPred p → DirectoryGate f → DirectoryGate g →
      DirectoryGate (fun x => if p x then f x else g x)
  | equal {f g : List Bool → AddressedGate} :
      DirectoryGate f → (∀ x, f x = g x) → DirectoryGate g

namespace DirectoryGate

/-- A fixed literal has a constant-size description. -/
theorem constant (b : Bool) : DirectoryGate (fun _ => .constant b) :=
  .literal (FPPred.const _)

/-- A literal may depend on a certified address test. -/
theorem test {p : List Bool → Prop} [DecidablePred p] (hp : FPPred p) :
    DirectoryGate (fun x => .constant (decide (p x))) :=
  .literal (hp.of_iff (fun x => by simp))

private theorem literalCode {b : List Bool → Bool} (hb : FPPred fun x => b x = true) :
    (fun x => [false, false, b x]) ∈ FP := by
  refine mem_FP_of_eq (FPPred.ite_mem_FP hb (constFn_mem_FP [false, false, true])
    (constFn_mem_FP [false, false, false])) fun x => ?_
  cases b x <;> simp

private theorem operandCode {i : List Bool → ℕ} (hi : DirectoryNat i) (neg : Bool) :
    (fun x => [false, true, neg] ++ (i x).bits) ∈ FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP [false, true, neg]) hi

private theorem twoOperandCode {i j : List Bool → ℕ} (hi : DirectoryNat i)
    (hj : DirectoryNat j) (disj : Bool) :
    (fun x => [true, false, disj] ++ pair (i x).bits (j x).bits) ∈ FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP [true, false, disj]) (mem_FP_pair hi hj)

/-- The machine can emit the typed gate code, including the implicit zero
registers used at out-of-range operand addresses. -/
theorem code_mem_FP {f : List Bool → AddressedGate} (h : DirectoryGate f)
    {width : List Bool → ℕ} (hw : DirectoryNat width) :
    (fun x => ((f x).restrict (width x)).code) ∈ FP := by
  induction h with
  | literal hb => exact literalCode hb
  | @copy i hi =>
    refine mem_FP_of_eq (FPPred.ite_mem_FP (hi.lt hw) (operandCode hi false)
      (constFn_mem_FP [false, false, false])) fun x => ?_
    by_cases h : i x < width x <;> simp [AddressedGate.restrict, ParallelBitGate.code, h]
  | @neg i hi =>
    refine mem_FP_of_eq (FPPred.ite_mem_FP (hi.lt hw) (operandCode hi true)
      (constFn_mem_FP [false, false, true])) fun x => ?_
    by_cases h : i x < width x <;> simp [AddressedGate.restrict, ParallelBitGate.code, h]
  | @conj i j hi hj =>
    refine mem_FP_of_eq (FPPred.ite_mem_FP ((hi.lt hw).and (hj.lt hw)) (twoOperandCode hi hj false)
      (constFn_mem_FP [false, false, false])) fun x => ?_
    by_cases h : i x < width x <;> by_cases k : j x < width x <;>
      simp [AddressedGate.restrict, ParallelBitGate.code, h, k]
  | @disj i j hi hj =>
    have hl := FPPred.ite_mem_FP (hj.lt hw) (twoOperandCode hi hj true) (operandCode hi false)
    have hr := FPPred.ite_mem_FP (hj.lt hw) (operandCode hj false) (constFn_mem_FP [false,
      false, false])
    refine mem_FP_of_eq (FPPred.ite_mem_FP (hi.lt hw) hl hr) fun x => ?_
    by_cases h : i x < width x <;> by_cases k : j x < width x <;>
      simp [AddressedGate.restrict, ParallelBitGate.code, h, k]
  | @branch p _ f g hp _ _ hf hg =>
    refine mem_FP_of_eq (FPPred.ite_mem_FP hp hf hg) fun x => ?_
    by_cases h : p x <;> simp [h]
  | equal _ he h => exact mem_FP_of_eq h fun x => by rw [he]

/-- Restriction and rebasing preserve a compact gate description. -/
theorem inBlock {f : List Bool → AddressedGate} (h : DirectoryGate f)
    {width offset : List Bool → ℕ} (hw : DirectoryNat width) (ho : DirectoryNat offset) :
    DirectoryGate (fun x => ((f x).restrict (width x)).atOffset (offset x)) := by
  induction h with
  | literal hb => exact .literal hb
  | @copy i hi =>
    exact (DirectoryGate.branch (hi.lt hw) (.copy (ho.add hi)) (constant false)).equal fun x => by
      by_cases h : i x < width x <;> simp [AddressedGate.restrict, ParallelBitGate.atOffset, h]
  | @neg i hi =>
    exact (DirectoryGate.branch (hi.lt hw) (.neg (ho.add hi)) (constant true)).equal fun x => by
      by_cases h : i x < width x <;> simp [AddressedGate.restrict, ParallelBitGate.atOffset, h]
  | @conj i j hi hj =>
    exact (DirectoryGate.branch ((hi.lt hw).and (hj.lt hw)) (.conj (ho.add hi) (ho.add hj))
      (constant false)).equal
      fun x => by
        by_cases h : i x < width x <;> by_cases k : j x < width x <;>
          simp [AddressedGate.restrict, ParallelBitGate.atOffset, h, k]
  | @disj i j hi hj =>
    exact (DirectoryGate.branch (hi.lt hw)
      (.branch (hj.lt hw) (.disj (ho.add hi) (ho.add hj)) (.copy (ho.add hi)))
      (.branch (hj.lt hw) (.copy (ho.add hj)) (constant false))).equal fun x => by
        by_cases h : i x < width x <;> by_cases k : j x < width x <;>
          simp [AddressedGate.restrict, ParallelBitGate.atOffset, h, k]
  | @branch p _ f g hp _ _ hf hg =>
    exact (DirectoryGate.branch hp hf hg).equal (fun x => by by_cases h : p x <;> simp [h])
  | equal _ he h =>
    exact .equal h (fun x => by rw [he])

end DirectoryGate

end RelativizedClasses
