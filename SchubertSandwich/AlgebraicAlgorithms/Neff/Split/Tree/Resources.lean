import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Tree.Correct
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Tree.LeafDirectory
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Padded.TreeDirectory
import SchubertSandwich.RelativizedClasses.Lengths
import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.ReadoutResetBudget

/-! # The uniform tree family: compact tree depth, directory, unary depth, length bound -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The tree depth `24 * (log2 initialDegree + 1)` read from the compact shape. -/
def treeDepthFn (x : List Bool) : ℕ := 24 * (Nat.log2 (Nat.fromBitsLE (pairFst x)) + 1)

/-- Reading the encoded shape gives the prescribed split-tree depth. -/
theorem treeDepthFn_encode (s : NeffRealSplitShape) : treeDepthFn s.encode = s.treeDepth := by
  simp only [treeDepthFn, NeffRealSplitShape.encode, pairFst_pair, Nat.fromBitsLE_bits,
    NeffRealSplitShape.treeDepth]

/-- The logarithm plus one is the bit length with a minimum of one. -/
theorem log2_succ_eq_max_size (n : ℕ) : Nat.log2 n + 1 = max 1 n.size := by
  by_cases hn : n = 0
  · subst hn
    simp [Nat.log2_zero]
  · have h1 : n.size ≤ Nat.log2 n + 1 := Nat.size_le.mpr Nat.lt_log2_self
    have h2 : Nat.log2 n + 1 ≤ n.size := by
      by_contra h
      have hs : n.size ≤ Nat.log2 n := by omega
      have := Nat.size_le.mp hs
      exact absurd (Nat.log2_self_le hn) (by omega)
    omega

/-- The split-tree depth is computable in unary from the shape word. -/
theorem treeDepthFn_unary : UnaryFn treeDepthFn :=
  ((UnaryFn.const 24).mul ((UnaryFn.const 1).max (DirectoryNat.read
    pairFst_mem_FP).size_unary)).of_eq
    (fun x => by simp only [treeDepthFn, log2_succ_eq_max_size])

/-- The uniform family built from a word exponent and a child family. -/
abbrev neffTreeFamily (wordExponent : List Bool → ℕ) (child : List Bool → LayerSchedule) :
    List Bool → LayerSchedule :=
  fun x => neffTreeSchedule (child x) (wordExponent x) (treeDepthFn x)

/-- Uniform child schedules give a uniform directory for the padded tree. -/
theorem neffTreeFamily_directory {wordExponent : List Bool → ℕ} {child : List Bool → LayerSchedule}
    (hq : UnaryFn wordExponent) (hc : LayerDirectory child) :
    LayerDirectory (neffTreeFamily wordExponent child) := by
  have hT := binaryTreeScheduleDirectory hc treeDepthFn_unary
  have hL := (leafSchedule_directory hq).replicate (DirectoryNat.twoPow treeDepthFn_unary)
  have hT2 := hT.routeInto hL (route := fun x => treeLeafRoute (scaledPolynomialRecordWidth
    (wordExponent x))
      (leafSchedule (wordExponent x)).width) (by
    intro shape layer wire hf _ hw
    let Lw := (leafSchedule_directory hq).width.comp hf
    let Wd := (recordWidth_directory hq).comp hf
    exact DirectoryGate.branch ((hw.mod Lw).lt Wd)
      (DirectoryGate.copy (((hw.div Lw).mul Wd).add (hw.mod Lw))) (DirectoryGate.constant false))
  refine hT2.routeInto (LayerDirectory.source ((DirectoryNat.twoPow treeDepthFn_unary).mul
    (leafWidth_directory hq))) ?_
  intro shape layer wire hf _ hw
  let Lw := (leafSchedule_directory hq).width.comp hf
  let Rd := (leafWidth_directory hq).comp hf
  exact DirectoryGate.copy (((hw.div Rd).mul Lw).add (hw.mod Rd))

/-- Unary child depth gives unary depth for the padded tree. -/
theorem neffTreeFamily_depth_unary {wordExponent : List Bool → ℕ} {child : List Bool →
    LayerSchedule}
    (hq : UnaryFn wordExponent) (hd : UnaryFn (fun x => (child x).depth)) :
    UnaryFn (fun x => (neffTreeFamily wordExponent child x).depth) := by
  have hT : UnaryFn (fun x => (binaryTreeSchedule (child x) (treeDepthFn x)).depth) :=
    binaryTreeScheduleDepth_unary (A := child) hd treeDepthFn_unary
  have hL : UnaryFn (fun x => ((leafSchedule (wordExponent x)).replicate (2 ^ treeDepthFn
    x)).depth) :=
    (leafSchedule_depth_unary hq).of_eq (fun _ => rfl)
  have hT2 := routeIntoDepth_unary (A := fun x => binaryTreeSchedule (child x) (treeDepthFn x))
    (B := fun x => (leafSchedule (wordExponent x)).replicate (2 ^ treeDepthFn x)) hT hL
    (fun x => treeLeafRoute (scaledPolynomialRecordWidth (wordExponent x))
      (leafSchedule (wordExponent x)).width)
  exact routeIntoDepth_unary hT2 ((UnaryFn.const 0).of_eq (fun _ => rfl)) _

/-- The encoded shape uses at most sixteen times the parameter size. -/
theorem treeShape_encode_length_le (s : NeffRealSplitShape) :
    s.encode.length ≤ 16 * s.parameterSize := by
  simp only [NeffRealSplitShape.encode, NeffRealSplitShape.parameterSize, pair_length,
    Nat.size_eq_bits_len]
  omega

/-- A unary function of the compact shape is bounded by a fixed power of the parameter size. -/
theorem treeShape_unary_bound {f : List Bool → ℕ} (hf : UnaryFn f) :
    ∃ constant power : ℕ, 0 < constant ∧
      ∀ s : NeffRealSplitShape, f s.encode ≤ constant * s.parameterSize ^ power := by
  obtain ⟨p, hp⟩ := unaryFn_polynomial_bound hf
  obtain ⟨constant, power, hpos, bound⟩ := registerPolynomial_bound p 16
  refine ⟨constant, power, hpos, fun s => ?_⟩
  have h1 : 1 ≤ s.parameterSize := by unfold NeffRealSplitShape.parameterSize; omega
  exact (hp s.encode).trans (bound s.parameterSize h1 s.encode.length (treeShape_encode_length_le
    s))

end RelativizedClasses
