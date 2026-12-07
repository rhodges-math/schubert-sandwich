import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Node.DispatchDegree
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Tree.LeafDirectory

/-! # Directory and unary depth of the degree dispatch -/

namespace RelativizedClasses

open Complexity

section

variable {q : List Bool → ℕ}

/-- The descending coefficient flag bank has a uniform connection directory. -/
theorem degFlagBank_directory (hq : UnaryFn q) :
    LayerDirectory (fun x => degFlagBank (q x)) := by
  refine (LayerDirectory.source (recordWidth_directory hq)).routeInto
    ((balancedDisjunctionDirectory hq).replicate (DirectoryNat.twoPow hq)) ?_
  intro shape layer wire hf _ hw
  let N := (DirectoryNat.twoPow hq).comp hf
  exact DirectoryGate.copy ((((N.sub (DirectoryNat.constant 1)).sub (hw.div N)).mul N).add
    (hw.mod N))

/-- The first-nonzero degree mask has a uniform connection directory. -/
theorem degreeMask_directory (hq : UnaryFn q) :
    LayerDirectory (fun x => degreeMask (q x)) := by
  refine (degFlagBank_directory hq).routeInto (firstPassingDirectory hq) ?_
  intro shape layer wire hf _ hw
  exact DirectoryGate.copy (hw.mul ((DirectoryNat.twoPow hq).comp hf))

/-- The degree mask adds five layers to the word exponent. -/
theorem degreeMask_depth (q : ℕ) : (degreeMask q).depth = 2 * q + 5 := by
  change (0 + (1 + q)) + (1 + (0 + (1 + q) + 2)) = _
  omega

/-- The degree mask's depth is computable in unary from the word exponent. -/
theorem degreeMask_depth_unary (hq : UnaryFn q) :
    UnaryFn (fun x => (degreeMask (q x)).depth) :=
  ((hq.add hq).add (UnaryFn.const 5)).of_eq (fun x => by rw [degreeMask_depth]; omega)

/-- **Directory of the degree dispatch.** The branch family is given over a compact shape and a
compactly computed degree. -/
theorem degreeDispatch_directory {branch : List Bool → ℕ → LayerSchedule}
    {Wb Db R : List Bool → ℕ}
    (hbranch : ∀ {shape : List Bool → List Bool} {block : List Bool → ℕ}, shape ∈ FP →
      DirectoryNat block → LayerDirectory (fun x => branch (shape x) (block x)))
    (hq : UnaryFn q) (hWb : DirectoryNat Wb) (hDb : DirectoryNat Db) (hR : DirectoryNat R) :
    LayerDirectory (fun x => degreeDispatch (branch x) (q x) (Wb x) (Db x) (R x)) := by
  refine indexedDispatch_directory (arm := fun x i => branch x (2 ^ q x - 1 - i))
    (degreeMask_directory hq) ?_ hq hWb hDb hR
  intro shape block hf hb
  exact hbranch hf ((((DirectoryNat.twoPow hq).comp hf).sub (DirectoryNat.constant 1)).sub hb)

/-- **Unary depth of the degree dispatch**, given a unary depth bound for all branches. -/
theorem degreeDispatch_depth_unary {branch : List Bool → ℕ → LayerSchedule}
    {Wb Db R : List Bool → ℕ} (hq : UnaryFn q) (hDb : UnaryFn Db)
    (hD : ∀ x d, d < 2 ^ q x → (branch x d).depth ≤ Db x) :
    UnaryFn (fun x => (degreeDispatch (branch x) (q x) (Wb x) (Db x) (R x)).depth) :=
  indexedDispatch_depth_unary (arm := fun x i => branch x (2 ^ q x - 1 - i))
    (degreeMask_depth_unary hq) hq hDb
    (fun x => hD x _ (by have := Nat.two_pow_pos (q x); omega))

end

end RelativizedClasses
