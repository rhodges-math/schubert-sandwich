import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.TestSelCandProg
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.GcdDepth
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.UnaryDepth
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Bounds.ComposedDepth
import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourArithmeticDepth
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.ProductDirectory
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.AdderDirectory
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.PrimitiveDirs
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.MagnitudeDirectory
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.DivisionDirectory
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TaylorShiftLoad
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.BitTests

/-! # Candidate bank: directories and unary depths of register programs

Each instruction is a file step `fileStep M W n m op sel route`. A family of instructions is good
when its operation has a directory and unary depth and its selector and route are directory
routers; programs of good families then have directories and unary depths. -/

namespace RelativizedClasses

open Complexity

/-! ## Instruction shape -/

/-- The operation of an instruction. -/
def Instr.op (q : ℕ) : Instr → LayerSchedule
  | .root d j _ _ => rootCore q d j
  | .bin o _ _ => o.schedule q
  | .mux _ _ _ => wordMuxSchedule (2 ^ q)
  | .nz _ => balancedDisjunction q
  | .floor w p _ _ => scaledFloorSchedule q w p
  | .eval d _ _ => taylorAtRecordSchedule q d
  | .gate _ => bitSource (2 ^ q)

/-- The output selector of an instruction. -/
def Instr.sel (q : ℕ) : Instr → ℕ → AddressedGate
  | .root d j _ _ => rootSel q d j (rcSchedule q d j).resultCount (rcSchedule q d
    (j + 1)).resultCount
  | .nz _ => flagSel
  | _ => AddressedGate.copy

/-- The input route of an instruction. -/
def Instr.route (q : ℕ) : Instr → ℕ → AddressedGate
  | .root _ _ Ep Em => taylorRoute q (.shl 0 0) (.shl 1 Ep) (.shl 1 Em)
  | .bin _ s1 s2 => binRoute q s1 s2
  | .mux f s1 s2 => muxRoute q (f.gate q) s1 s2
  | .nz s => fun t => s.gate q (recordWidth q) t
  | .floor _ _ s1 s2 => binRoute q s1 s2
  | .eval _ c s => taylorRoute q s (.shl 0 0) (.shl 1 c)
  | .gate g => g

/-- An instruction step is a routed register-file update with the specified operand schedule. -/
theorem Instr.step_eq (M : LayerSchedule) (q k : ℕ) (ι : Instr) :
    ι.step M q k =
      fileStep M (recordWidth q + k * 2 ^ q) (2 ^ q) ι.size (ι.op q) (ι.sel q) (ι.route q) := by
  cases ι <;> rfl

/-! ## Depths of the operations -/

private theorem candDetBankDepth (q size a b j : ℕ) :
    (remainderDeterminantBank q size a b j).depth =
      3 + (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q size).depth := by
  change 0 + (1 + (0 + (1 + (0 + (1 + (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q
    size).depth))))) = _
  omega

/-- A remainder candidate has unary depth (reproved; the original is private). -/
theorem candRemainderCandidateDepth_unary {q size a b j : List Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat size) :
    UnaryFn (fun x => (remainderCandidateSchedule (q x) (size x) (a x) (b x) (j x)).depth) := by
  let c := UnaryFn.const
  let source := fun x => remainderDeterminantBank (q x) (size x) (a x) (b x) (j x)
  let route := fun x => wordProductFactorRoute (q x)
    (remainderNumeratorOperand (q x) (size x) (a x) (b x) (j x))
  have hSource : UnaryFn (fun x => (source x).depth) :=
    ((c 3).add (PolynomialSystems.Berkowitz.berkowitzDeterminantDepth_unary hq hs)).of_eq
      fun x => (candDetBankDepth (q x) (size x) (a x) (b x) (j x)).symm
  exact (wordProductSumsDepth_unary hq hSource route).add ((c 1).add hq)

/-- A binary modular operation has unary-computable depth from the word exponent. -/
theorem binOpDepth_unary {q : List Bool → ℕ} (hq : UnaryFn q) (o : BinOp) :
    UnaryFn (fun x => (o.schedule (q x)).depth) := by
  let c := UnaryFn.const
  cases o with
  | mul => exact productDepth_unary hq
  | add => exact (((c 2).mul hq).add (c 8)).of_eq fun x => (carryAdder_depth (q x)).symm
  | sub => exact (((c 2).mul hq).add (c 10)).of_eq fun x =>
    (PolynomialSystems.Berkowitz.wordSubtractSchedule_depth (q x)).symm

/-- The linear-quotient root circuit has unary depth from the word exponent and degree. -/
theorem rootCoreDepth_unary {q d j : List Bool → ℕ} (hq : UnaryFn q) (hd : DirectoryNat d) :
    UnaryFn (fun x => (rootCore (q x) (d x) (j x)).depth) := by
  have h2d : DirectoryNat (fun x => 2 * d x) := (DirectoryNat.constant 2).mul hd
  have r1 : UnaryFn (fun x => (rcSchedule (q x) (d x) (j x)).depth) :=
    candRemainderCandidateDepth_unary (a := d) (b := fun x => d x - 1) hq h2d
  have r2 : UnaryFn (fun x => (rcSchedule (q x) (d x) (j x + 1)).depth) :=
    candRemainderCandidateDepth_unary (a := d) (b := fun x => d x - 1) (j := fun x =>
      j x + 1) hq h2d
  have h0 : UnaryFn (fun x => (bitSource (pairWidth (q x))).depth) := UnaryFn.const 0
  exact routeIntoDepth_unary (taylorShiftDepth_unary hq d)
    (parallelPairDepth_unary r1 (parallelPairDepth_unary r2 h0)) _

/-- Fixed-scale division has unary-computable depth in the word exponent. -/
theorem scaledFloorDepth_unary {q : List Bool → ℕ} (hq : UnaryFn q) (w p : List Bool → ℕ) :
    UnaryFn (fun x => (scaledFloorSchedule (q x) (w x) (p x)).depth) := by
  have h0 : UnaryFn (fun x => (bitSource (2 * 2 ^ q x)).depth) := UnaryFn.const 0
  exact routeIntoDepth_unary h0 (parallelDivisionDepth_unary hq w) _

/-- Evaluating the Taylor record has unary-computable depth in the word exponent. -/
theorem taylorAtRecordDepth_unary {q : List Bool → ℕ} (hq : UnaryFn q) (d : List Bool → ℕ) :
    UnaryFn (fun x => (taylorAtRecordSchedule (q x) (d x)).depth) := by
  have h0 : UnaryFn (fun x => (bitSource (3 * 2 ^ q x)).depth) := UnaryFn.const 0
  exact routeIntoDepth_unary (taylorShiftDepth_unary hq d) h0 _

/-! ## Directories of the operations -/

/-- The linear-quotient root circuit has a uniform directory from its degree and row index. -/
theorem rootCoreDirectory {q d j : List Bool → ℕ} (hq : UnaryFn q) (hd : DirectoryNat d)
    (hj : DirectoryNat j) : LayerDirectory (fun x => rootCore (q x) (d x) (j x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  have h2d : DirectoryNat (fun x => 2 * d x) := (c 2).mul hd
  have hd1 : DirectoryNat (fun x => d x - 1) := hd.sub (c 1)
  have r1 : LayerDirectory (fun x => rcSchedule (q x) (d x) (j x)) :=
    remainderCandidateDirectory hq h2d hd hd1 hj
  have r2 : LayerDirectory (fun x => rcSchedule (q x) (d x) (j x + 1)) :=
    remainderCandidateDirectory hq h2d hd hd1 (hj.add (c 1))
  have src : LayerDirectory (fun x => bitSource (pairWidth (q x))) :=
    LayerDirectory.source ((c 2).mul (n.mul n))
  exact (taylorShiftDirectory hq hd).routeInto (r1.parallelPair (r2.parallelPair src))
    (fun _ _ hw => .copy hw)

/-- The selected binary operation has a uniform connection directory. -/
theorem binOpDirectory {q : List Bool → ℕ} (hq : UnaryFn q) (o : BinOp) :
    LayerDirectory (fun x => o.schedule (q x)) := by
  cases o with
  | mul => exact productDirectory hq
  | add => exact carryAdderDirectory hq
  | sub => exact PolynomialSystems.Berkowitz.wordSubtractDirectory hq

end RelativizedClasses
