import SchubertSandwich.Paper.ShnpCheckSpec

/-! # The certificate check on well-formed inputs

On `certificateTuple n L (List.ofFn a) (pair z bits)`, with `z` a balanced triple of rank
`n = inputDimension z ≥ 2`, the integer check `Sandwich.ShnpAccepts` accepts exactly when the grid
point read from `bits` passes the certificate test `Sandwich.ShnpPasses` for the target `t(a)`
of (6.23) and the tolerance exponent `T = b(n) · 4d(L + 2)`
(`Sandwich.shnpAccepts_shnpTuple_iff`).
-/

noncomputable section

namespace Sandwich

open Complexity ConditionalCounting Encodings LinearProgramming RelativizedClasses

/-- The well-formed input for a triple code, a table and grid fields. -/
def shnpTuple (z : List Bool) (L : ℕ) (a : Fin L → Bool) (bits : List Bool) : List Bool :=
  StrongHardness.certificateTuple (inputDimension z) L (List.ofFn a) (pair z bits)

/-- The tolerance exponent `T = b(n) · 4d(L + 2)` at the rank of a triple code. -/
def shnpTol (b : Polynomial ℕ) (z : List Bool) (L : ℕ) : ℕ :=
  b.eval (inputDimension z) * targetRadiusExponent (coordinateDimension (inputDimension z)) L

/-- The check reads back the fields of a well-formed input. -/
theorem shnpTuple_fields (z : List Bool) (L : ℕ) (a : Fin L → Bool) (bits : List Bool) :
    shnpRank (shnpTuple z L a bits) = inputDimension z ∧ shnpLength (shnpTuple z L a bits) = L ∧
      shnpWord (shnpTuple z L a bits) = List.ofFn a ∧ shnpTriple (shnpTuple z L a bits) = z ∧
      shnpBits (shnpTuple z L a bits) = bits := by
  simp [shnpTuple, StrongHardness.certificateTuple, shnpRank, shnpLength, shnpWord, shnpTriple,
    shnpBits, pairFst_pair, pairSnd_pair]

/-- The target numerators of a table are the numerators of its dyadic pair. -/
theorem shnpTargetNum_ofFn (b d L : ℕ) (a : Fin L → Bool) (i : Fin d) :
    targetFromBits b a i =
      (shnpTargetNum b d L (List.ofFn a) i : ℝ) * ((2 : ℝ) ^ (b * (d * L)))⁻¹ := by
  have h := congrFun (targetDyadicPair_spec (d := d) b a).1 i
  rw [← h]
  unfold TargetDyadicPair.center targetDyadicPair targetRadix
  dsimp only
  congr 2
  unfold shnpTargetNum
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro r _
  simp [targetCoordinateNumber]

end Sandwich
