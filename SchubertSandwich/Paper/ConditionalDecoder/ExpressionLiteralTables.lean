import SchubertSandwich.Paper.ConditionalDecoder.RationalProgramLiterals
import SchubertSandwich.Paper.ConditionalWireBundle
import SchubertSandwich.Paper.ConditionalWireExtension

/-! # Read the rational literals of an expression bundle without a choice operation -/

noncomputable section

namespace Sandwich

open RealAlgebraicSets

/-- A variable expression contains no gate literals. -/
def CompiledWire.inputLiterals {ι : Type*} (i : ι) : RationalProgramLiterals (CompiledWire.input
    i).program :=
  ⟨Fin.elim0, fun j => Fin.elim0 j⟩

/-- A constant expression retains its original rational numerator and denominator. -/
def CompiledWire.literalLiterals {ι : Type*} (q : ℚ) :
    RationalProgramLiterals (CompiledWire.literal (ι := ι) q).program := by
  refine ⟨fun _ => q, ?_⟩
  intro i r h
  have hi₀ : i.val = 0 := by
    have hlt := i.isLt
    change i.val < 1 at hlt
    omega
  have hi : i = ⟨0, by change 0 < 1; decide⟩ := Fin.ext hi₀
  subst i
  change ArithmeticGate.constant (q : ℝ) = .constant r at h
  exact (ArithmeticGate.constant.inj h).symm

/-- Joining two expressions appends their data and adds a gate with no constant literal. -/
def CompiledWire.binaryLiterals {ι : Type*} (op : WireBinOp) {a b : CompiledWire ι}
    (first : RationalProgramLiterals a.program) (second : RationalProgramLiterals b.program) :
    RationalProgramLiterals (CompiledWire.binary op a b).program := by
  have code := first.append (second.renameVariables (Sum.inl : ι → ι ⊕ Fin a.program.size))
  unfold CompiledWire.binary
  dsimp only
  refine code.push _ 0 ?_
  intro c h
  cases op <;> cases h

/-- Literal readback follows the same recursive compilation as the expression itself. -/
def RationalWireExpr.compileLiterals {ι : Type*} :
    (e : RationalWireExpr ι) → RationalProgramLiterals e.compile.program
  | .wire i => CompiledWire.inputLiterals i
  | .literal q => CompiledWire.literalLiterals q
  | .add a b => CompiledWire.binaryLiterals .add a.compileLiterals b.compileLiterals
  | .sub a b => CompiledWire.binaryLiterals .sub a.compileLiterals b.compileLiterals
  | .mul a b => CompiledWire.binaryLiterals .mul a.compileLiterals b.compileLiterals
  | .div a b => CompiledWire.binaryLiterals .div a.compileLiterals b.compileLiterals

/-- Bundling expressions concatenates their exact rational literals in the indexed gate order. -/
def WireBundle.compileLiterals {ι : Type*} : {k : ℕ} → (e : Fin k → RationalWireExpr ι) →
    RationalProgramLiterals (WireBundle.compile e).program
  | 0, _ => ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | k + 1, e => (e 0).compileLiterals.append
      ((compileLiterals (fun i : Fin k => e i.succ)).renameVariables Sum.inl)

/-- An expression extension has the corresponding literal data even when its new gates
refer to old saved wires. -/
def RationalProgramLiterals.extend {ι : Type*} {k : ℕ} {p : TargetRationalProgram ι}
    (literals : RationalProgramLiterals p) (e : Fin k → RationalWireExpr (ι ⊕ Fin p.size)) :
    RationalProgramLiterals (p.extend e) :=
  literals.append (WireBundle.compileLiterals e)

/-- Validity bounds apply to the exact decoded rational rather than merely an existential
representative. -/
theorem RationalProgramLiterals.fits {ι : Type*} {p : TargetRationalProgram ι}
    {D : Set (ι → ℝ)} {B : ℕ} (literals : RationalProgramLiterals p) (valid : p.Valid D B) :
    ∀ i r, p.gate i = .constant r → r = (literals.literal i : ℝ) ∧
      (literals.literal i).num.natAbs.size + (literals.literal i).den.size ≤ B := by
  intro i r hg
  have hi := valid i
  rw [hg] at hi
  obtain ⟨q, hq, hf⟩ := hi
  have hc := literals.correct i r hg
  have hq' : literals.literal i = q := Rat.cast_injective (hc.symm.trans hq)
  exact ⟨hc, hq'.symm ▸ hf⟩

end Sandwich

