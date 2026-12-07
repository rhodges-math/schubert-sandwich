import SchubertSandwich.Paper.CompressionLengthFP
import SchubertSandwich.Paper.RawTargetData
import SchubertSandwich.RelativizedClasses.SeedPadding

/-! # Polynomial-time lengths for a short seed code

The accuracy is one. The rank determines the description width and the padded
input width of the seed projection.
-/

noncomputable section

namespace Sandwich

open Complexity Encodings RelativizedClasses

/-- The Schubert input paired with accuracy one for the omitted-seed circuit. -/
def compressionContext (x : List Bool) : List Bool :=
  accuracyPair x 1

/-- Pairing the input with accuracy one is polynomial-time. -/
theorem compressionContext_mem_FP : compressionContext ∈ FP :=
  accuracyPair_mem_FP (UnaryFn.const 1)

/-- The omitted-seed circuit always uses accuracy one. -/
theorem compressionContext_accuracy (x : List Bool) :
    inputAccuracy (compressionContext x) = 1 := by
  simp only [compressionContext, inputAccuracy_accuracyPair]

/-- The truncated code has the width prescribed for the parsed rank and mesh. -/
def compressedSeedLength (x : List Bool) : ℕ :=
  let y := compressionContext x
  shortSeedBits (inputRank y) (sourcePrecision (inputRank y) (inputAccuracy y))

/-- The geometric program takes one fewer bit than the seed, with width one elsewhere. -/
def compressionArity (x : List Bool) : ℕ := max 1 (rawSeedLength (compressionContext x) - 1)

/-- The input width of the length-increasing program is polynomial-time in unary. -/
theorem compressionArity_unary : UnaryFn compressionArity := by
  have h := (rawSeedLength_unary.comp compressionContext_mem_FP).sub (UnaryFn.const 1)
  refine (UnaryFn.ite (FPPred.le (UnaryFn.const 1) h) h (UnaryFn.const 1)).of_eq fun x => ?_
  unfold compressionArity
  split_ifs with hx
  · exact (max_eq_right hx).symm
  · exact (max_eq_left (le_of_not_ge hx)).symm

private theorem compressedSeedLength_le_seed_sub {x : List Bool}
    (hx : NontrivialCode (compressionContext x)) :
    compressedSeedLength x ≤ rawSeedLength (compressionContext x) - 1 := by
  have hn : 0 < inputRank (compressionContext x) := by have := hx.2; omega
  unfold compressedSeedLength
  dsimp only
  rw [rawSeedLength_of_nontrivial hx, compressionContext_accuracy]
  have h := shortSeedBits_saving hn 1
  omega

/-- The length-increasing program has a positive input width on every string. -/
theorem compressionArity_pos (x : List Bool) : 0 < compressionArity x :=
  Nat.zero_lt_one.trans_le (le_max_left _ _)

/-- On the geometric branch the program's output width is exactly the seed length. -/
theorem compressionArity_succ {x : List Bool} (hx : NontrivialCode (compressionContext x)) :
    compressionArity x + 1 = rawSeedLength (compressionContext x) := by
  have hpos : 0 < compressedSeedLength x := by
    unfold compressedSeedLength shortSeedBits
    dsimp only
    omega
  have hsmall := hpos.trans_le (compressedSeedLength_le_seed_sub hx)
  unfold compressionArity
  rw [max_eq_right hsmall, Nat.sub_add_cancel (by omega)]

/-- Every nontrivial input has room for the short code in the length-increasing program. -/
theorem compressedSeedLength_le_arity {x : List Bool} (hx : NontrivialCode (compressionContext x)) :
    compressedSeedLength x ≤ compressionArity x :=
  (compressedSeedLength_le_seed_sub hx).trans (le_max_right _ _)

end Sandwich
