import SchubertSandwich.RelativizedClasses.CircuitIteration.PackedOracleCapacity
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.DirectoryNatArithmetic

/-! # Bounded oracle boot computes the input quota from two fields -/

namespace RelativizedClasses.CircuitIteration

open Complexity

/-- Measure just the first two delimited fields. They are present even in a clipped packet. -/
def oracleBootHeaderSize (word : List Bool) : ℕ :=
  2 * (pairFst word).length + 2 * (pairFst (pairSnd word)).length + 4

/-- The rank and length fields determine the short unary size measure. -/
theorem oracleBootHeaderSize_unary : UnaryFn oracleBootHeaderSize :=
  ((((UnaryFn.const 2).mul (UnaryFn.length pairFst_mem_FP)).add
    ((UnaryFn.const 2).mul (UnaryFn.length (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP)))).add
    (.const 4))

/-- The size measure is the length of the complete two-field header. -/
theorem oracleBootHeaderSize_spec (rank len tail : List Bool) :
    oracleBootHeaderSize (pair rank (pair len tail)) = (pair rank (pair len [])).length := by
  simp only [oracleBootHeaderSize, pairFst_pair, pairSnd_pair, pair_length, List.length_nil]
  omega

/-- Bound the packed state initially and throughout its later execution. -/
def oracleBootBound (p : Polynomial ℕ) (word : List Bool) : ℕ :=
  p.eval (oracleBootHeaderSize word)

/-- The header gives a unary bound polynomial in its own length. -/
theorem oracleBootBound_unary (p : Polynomial ℕ) : UnaryFn (oracleBootBound p) :=
  polynomial_eval_unary p oracleBootHeaderSize_unary

/-- An input beyond the quota is rejected after at most one symbol past the bound. -/
def oracleBootSeed (p : Polynomial ℕ) (word : List Bool) : List Bool :=
  if oracleBootBound p word < word.length + 2 then finalWord false else pair [] word

/-- Creating the initial state does not inspect any unread input symbol. -/
theorem oracleBootSeed_mem_FP (p : Polynomial ℕ) : oracleBootSeed p ∈ FP :=
  FPPred.ite_mem_FP (FPPred.lt (oracleBootBound_unary p)
    ((UnaryFn.length id_mem_FP).add (UnaryFn.const 2)))
    (constFn_mem_FP (finalWord false)) (mem_FP_pair (constFn_mem_FP []) id_mem_FP)

/-- On a valid header, the clipped copy is either the whole short input or an overlength flag. -/
theorem oracleBootSeed_take (p : Polynomial ℕ) (rank len tail : List Bool)
    (h : (pair rank (pair len [])).length ≤ p.eval (pair rank (pair len [])).length) :
    let raw := pair rank (pair len tail)
    let bound := p.eval (pair rank (pair len [])).length
    oracleBootSeed p (raw.take (bound + 1)) =
      if bound < raw.length + 2 then finalWord false else pair [] raw := by
  intro raw bound
  let fields := pair rank (pair len [])
  change fields.length ≤ bound at h
  have layout : raw = fields ++ tail := by simp only [raw, fields, pair, List.append_assoc,
    List.append_nil]
  have header : raw.take (bound + 1) = pair rank (pair len (tail.take (bound + 1 -
    fields.length))) := by
    rw [layout, List.take_append, List.take_of_length_le (by omega : fields.length ≤ bound + 1)]
    simp only [fields, pair, List.append_assoc, List.append_nil]
  have size : oracleBootBound p (raw.take (bound + 1)) = bound := by
    rw [header]
    exact congrArg p.eval (oracleBootHeaderSize_spec _ _ _)
  unfold oracleBootSeed
  rw [size, List.length_take]
  by_cases tooLong : bound < raw.length + 2
  · have cut : bound < min (bound + 1) raw.length + 2 := by omega
    rw [ite_eq_left cut, ite_eq_left tooLong]
  · have h' : raw.length ≤ bound := by omega
    rw [min_eq_right (h'.trans (Nat.le_succ _)), ite_eq_right tooLong, ite_eq_right tooLong,
      List.take_of_length_le (h'.trans (Nat.le_succ _))]

end RelativizedClasses.CircuitIteration
