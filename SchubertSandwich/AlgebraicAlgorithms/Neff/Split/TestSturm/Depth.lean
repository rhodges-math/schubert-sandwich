import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSturm.Core
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction2.TestStageKit

/-! # Tests layer: unary depth of the Sturm core

Every stage is a parallel bank, a balanced tree, or a fixed number of routes; the depth is a
polynomial in `q` plus the Berkowitz depth (which depends on `q` and the parity of the frame size).
No stage is sequential in the degree.
-/

namespace RelativizedClasses

open Complexity

private theorem firstPassing_depth (q : ℕ) : (firstPassingSchedule q).depth = q + 3 := by
  change 0 + (1 + q) + 2 = _
  omega

private theorem maskedBank_depth (q bits : ℕ) : (maskedBankSchedule q bits).depth = q + 2 := by
  change (0 + (1 + q)) + (1 + 0) = _
  omega

private theorem pairDegreeMask_depth (q : ℕ) : (pairDegreeMaskSchedule q).depth = 2 * q + 7 := by
  change 0 + (1 + ((q + (1 + (0 + (1 + (firstPassingSchedule q).depth)))) + (1 + 0))) = _
  rw [firstPassing_depth]
  omega

private theorem remainderDeterminantBank_depth (q size a b j : ℕ) :
    (remainderDeterminantBank q size a b j).depth =
      3 + (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q size).depth := by
  change 0 + (1 + (0 + (1 + (0 + (1 + (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q
    size).depth))))) = _
  omega

/-- The sign-variation schedule has depth `1 + q * (4 * q + 25)`. -/
theorem signVariationSchedule_depth (q : ℕ) :
    (signVariationSchedule q).depth = 1 + q * (4 * q + 25) := by
  change 0 + (1 + (0 + q * ((((0 + (1 + 4)) + (1 + (carryAdderSchedule q).depth)) +
    (1 + (carryAdderSchedule q).depth)) + (1 + 0) + 1))) = _
  rw [carryAdder_depth]
  ring

section Depth

variable {q : List Bool → ℕ} (hq : UnaryFn q)
include hq

omit hq in
private theorem src_depth (w : List Bool → ℕ) : UnaryFn (fun x => (bitSource (w x)).depth) :=
  UnaryFn.const 0

private theorem zrep_depth (k : List Bool → ℕ) :
    UnaryFn (fun x => ((balancedDisjunction (q x)).replicate (k x)).depth) := hq

private theorem wsum_depth (k : List Bool → ℕ) :
    UnaryFn (fun x => ((wordSumSchedule (q x)).replicate (k x)).depth) := wordSumDepth_unary hq

/-- Any parallel bank of sign-variation schedules has unary-computable depth in the word
exponent. -/
theorem signVariationDepth_unary (k : List Bool → ℕ) :
    UnaryFn (fun x => ((signVariationSchedule (q x)).replicate (k x)).depth) :=
  ((UnaryFn.const 1).add (hq.mul (((UnaryFn.const 4).mul hq).add (UnaryFn.const 25)))).of_eq
    fun x => (signVariationSchedule_depth (q x)).symm

/-- The row arm's depth is unary-computable from the word exponent and determinant size. -/
theorem sturmRowArmDepth_unary {S : List Bool → ℕ} (hS : DirectoryNat S) (A B j : List Bool → ℕ) :
    UnaryFn (fun x => (sturmRowArm (q x) (S x) (A x) (B x) (j x)).depth) := by
  have hdet : UnaryFn (fun x => (remainderDeterminantBank (q x) (S x) (A x) (B x) (j x)).depth) :=
    ((UnaryFn.const 3).add (PolynomialSystems.Berkowitz.berkowitzDeterminantDepth_unary hq
      hS)).of_eq
      fun x => (remainderDeterminantBank_depth (q x) (S x) (A x) (B x) (j x)).symm
  have hnum := wordProductSumsDepth_unary hq hdet
    (fun x => wordProductFactorRoute (q x) (remainderNumeratorOperand (q x) (S x) (A x)
      (B x) (j x)))
  have hstage := extendWithDepth_unary
    (s := fun x => remainderNumeratorSchedule (q x) (S x) (A x) (B x) (j x))
    (t := fun x => wordSumSchedule (q x)) hnum (wordSumDepth_unary hq)
    (fun x => wordSumRoute (q x) (sturmRowSumGate (q x)))
  have hwords := parallelPairDepth_unary
    (A := fun x => sturmNumeratorStage (q x) (S x) (A x) (B x) (j x))
    (B := fun x => remainderDeterminantBank (q x) (S x) (A x) (B x) (j x)) hstage hdet
  exact extendWithDepth_unary (s := fun x => sturmRowWords (q x) (S x) (A x) (B x) (j x))
    (t := fun x => (balancedDisjunction (q x)).replicate 3) hwords (zrep_depth hq _)
    (fun x => blockRoute (balancedDisjunction (q x)).width (balancedDisjunction (q x)).literalCount
      (sturmRowZeroGate (q x) (S x) (A x) (B x) (j x)))

/-- The head arm's depth is unary-computable independently of the leading degree index. -/
theorem sturmHeadArmDepth_unary (m : List Bool → ℕ) :
    UnaryFn (fun x => (sturmHeadArm (q x) (m x)).depth) := by
  have hstage := extendWithDepth_unary (s := fun x => bitSource (sturmPairLiterals (q x)))
    (t := fun x => wordSumSchedule (q x)) (src_depth _) (wordSumDepth_unary hq)
    (fun x => wordSumRoute (q x) (sturmHeadSumGate (q x) (m x)))
  exact extendWithDepth_unary (s := fun x => sturmHeadStage (q x) (m x))
    (t := fun x => (balancedDisjunction (q x)).replicate 2) hstage (zrep_depth hq _)
    (fun x => blockRoute (balancedDisjunction (q x)).width (balancedDisjunction (q x)).literalCount
      (sturmHeadZeroGate (q x)))

/-- The Boolean sign logic has unary-computable depth from the word exponent. -/
theorem sturmLogicDepth_unary (a b : List Bool → ℕ) :
    UnaryFn (fun x => (sturmLogic (q x) (a x) (b x)).depth) := by
  have hF : UnaryFn (fun x => ((firstPassingSchedule (q x)).replicate (2 ^ q x)).depth) :=
    (hq.add (UnaryFn.const 3)).of_eq fun x => (firstPassing_depth (q x)).symm
  have hP : UnaryFn (fun x => (prefixCountSchedule (q x)).depth) :=
    routeIntoDepth_unary (A := fun x => bitSource (2 ^ q x))
      (B := fun x => prefixCountBank (q x)) (src_depth _) (wsum_depth hq (fun x => 2 ^ q x))
      (fun x => prefixCountRoute (q x))
  have h1 := extendWithDepth_unary (s := fun x => bitSource (sturmArmLiterals (q x)))
    (t := fun x => (firstPassingSchedule (q x)).replicate (2 ^ q x)) (src_depth _) hF
    (fun x => blockRoute (firstPassingSchedule (q x)).width (firstPassingSchedule
      (q x)).literalCount
      (sturmNextGate (q x) (a x) (b x)))
  have h2 := extendWithDepth_unary (s := fun x => sturmLogic1 (q x) (a x) (b x))
    (t := fun x => (wordSumSchedule (q x)).replicate (2 ^ q x)) h1 (wsum_depth hq _)
    (fun x => blockRoute (wordSumSchedule (q x)).width (wordSumSchedule (q x)).literalCount
      (fun j => wordSumRoute (q x) (sturmStepTermGate (q x) (a x) (b x) j)))
  have h3 := extendWithDepth_unary (s := fun x => sturmLogic2 (q x) (a x) (b x))
    (t := fun x => prefixCountSchedule (q x)) h2 hP
    (fun x i => sturmStepGate (q x) (b x) (2 ^ q x - 1 - i) 0)
  have h4 := extendWithDepth_unary (s := fun x => sturmLogic3 (q x) (a x) (b x))
    (t := fun x => (wordSumSchedule (q x)).replicate (2 * 2 ^ q x)) h3 (wsum_depth hq _)
    (fun x => blockRoute (wordSumSchedule (q x)).width (wordSumSchedule (q x)).literalCount
      (fun blk => wordSumRoute (q x) (sturmPosTermGate (q x) (a x) (b x) blk)))
  have h5 := extendWithDepth_unary (s := fun x => sturmLogic4 (q x) (a x) (b x))
    (t := fun x => bitSource (2 * 2 ^ q x)) h4 (src_depth _)
    (fun x => sturmPresentGate (q x) (a x) (b x))
  exact routeIntoDepth_unary (A := fun x => sturmLogic5 (q x) (a x) (b x))
    (B := fun x => (signVariationSchedule (q x)).replicate 2) h5 (signVariationDepth_unary hq _)
    (fun x => blockRoute (signVariationSchedule (q x)).width (signVariationSchedule
      (q x)).literalCount
      (sturmSignGate (q x)))

/-- The full remainder and head arm has unary-computable depth given its size directory. -/
theorem sturmArmDepth_unary {S : List Bool → ℕ} (hS : DirectoryNat S) (a b : List Bool → ℕ) :
    UnaryFn (fun x => (sturmArm (q x) (S x) (a x) (b x)).depth) := by
  have hrow := broadcastFamilyDepth_unary (A := fun x => sturmRowArm (q x) (S x) (a x) (b x))
    (blocks := fun x => 2 ^ q x) (sturmRowArmDepth_unary hq hS a b (fun _ => 0))
  have h1 := parallelPairDepth_unary (A := fun x => sturmRowBank (q x) (S x) (a x) (b x))
    (B := fun x => sturmHeadArm (q x) (a x - b x)) hrow (sturmHeadArmDepth_unary hq _)
  exact routeIntoDepth_unary (A := fun x => sturmStage1 (q x) (S x) (a x) (b x))
    (B := fun x => sturmLogic (q x) (a x) (b x)) h1 (sturmLogicDepth_unary hq a b)
    (fun x w => .copy (sturmCompactAddr (q x) (S x) (a x) (b x) w))

/-- The addressed Sturm core has unary-computable depth given its matrix size directory. -/
theorem sturmCoreDepth_unary {size : List Bool → ℕ} (hs : DirectoryNat size) :
    UnaryFn (fun x => (sturmCore (q x) (size x)).depth) := by
  have hS : DirectoryNat (fun x => 3 * size x + 1) :=
    ((DirectoryNat.constant 3).mul hs).add (DirectoryNat.constant 1)
  have harm := sturmArmDepth_unary hq hS (fun x => size x + 1 + 0) (fun _ => 0)
  have hbank := broadcastFamilyDepth_unary
    (A := fun x => sturmDispatchArm (q x) (3 * size x + 1) (size x + 1)) (blocks := fun x =>
      2 ^ q x) harm
  have hA := extendWithDepth_unary (s := fun x => bitSource (sturmPairLiterals (q x)))
    (t := fun x => sturmDispatchBank (q x) (3 * size x + 1) (size x + 1)) (src_depth _) hbank
    (fun _ => AddressedGate.copy)
  have hM : UnaryFn (fun x => (pairDegreeMaskSchedule (q x)).depth) :=
    (((UnaryFn.const 2).mul hq).add (UnaryFn.const 7)).of_eq fun x => (pairDegreeMask_depth
      (q x)).symm
  have hB := extendWithDepth_unary (s := fun x => sturmDispatchFrameA (q x) (3 * size x + 1)
    (size x + 1))
    (t := fun x => pairDegreeMaskSchedule (q x)) hA hM
    (fun x k => .copy ((sturmDispatchBank (q x) (3 * size x + 1) (size x + 1)).width + k))
  have hK : UnaryFn (fun x => (maskedBankSchedule (q x) (2 * 2 ^ q x)).depth) :=
    (hq.add (UnaryFn.const 2)).of_eq fun x => (maskedBank_depth (q x) _).symm
  have hD := routeIntoDepth_unary
    (A := fun x => sturmDispatchFrameB (q x) (3 * size x + 1) (size x + 1))
    (B := fun x => maskedBankSchedule (q x) (2 * 2 ^ q x)) hB hK
    (fun x => maskedBankGatherRoute (q x) (fun j => (parallelDegreeMask (q x)).width + j)
      (sturmDispatchRecord (q x) (3 * size x + 1) (size x + 1)))
  exact routeIntoDepth_unary (A := fun x => bitSource (sturmPairLiterals (q x)))
    (B := fun x => sturmDispatch (q x) (3 * size x + 1) (size x + 1)) (src_depth _) hD
    (fun x => sturmStarGate (q x) (size x + 1))

end Depth

end RelativizedClasses
