import SchubertSandwich.CubeCovers.DiscrepancyCover
import SchubertSandwich.LinearProgramming.Matrix.RowReductionScaleFP
import SchubertSandwich.LinearProgramming.Matrix.InversePredicates
import SchubertSandwich.LinearProgramming.Matrix.SlabBoxFP

/-! # Homogeneous integer data for discrepancy decoding

The target displacement is represented by its integer numerator. Clearing the inverse
and normal denominators gives one integer row interval in each of the three cases.
-/

noncomputable section

namespace Sandwich

open CubeCovers Complexity LinearProgramming Matrix

/-- The exact largest absolute row sum of the total inverse numerator matrix. -/
def compressionInverseRowMax (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ) : ℤ :=
  safeInverseRowSum B d D (argmaxIdx (safeInverseRowSum B d D) d)

/-- The normal numerator applied to one active coefficient column, zero on unused columns. -/
def compressionNormalAction (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ) (j : ℕ) : ℤ :=
  if j < d then slabDot d (slabNormalNumerator B d D) (fun i => B i j) else 0

/-- The cleared symmetric bad-case row tolerance. -/
def compressionSlabBadRhs (B : ℕ → ℕ → ℤ) (d : ℕ) (D R E : ℤ) : ℤ :=
  R * slabOneNorm d (compressionNormalAction B d D) +
    E * D * slabOneNorm d (slabNormalNumerator B d D)

/-- Case zero is bad; a good matrix uses case one exactly when `a² h ≤ 1`. -/
def compressionSlabCase (B : ℕ → ℕ → ℤ) (d : ℕ) (D R Budget : ℤ) : ℕ := by
  classical
  exact if inverseGoodTest B d D Budget D then
    if (compressionInverseRowMax B d D) ^ 2 * (2 * R) ≤ (safeInverseDen B d) ^ 2 * D
    then 1 else 2
  else 0

/-- The homogeneous integer row acting on target-minus-value numerators. -/
def compressionSlabRow (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ)
    (caseTag row : ℕ) (negative : Bool) (i : ℕ) : ℤ :=
  if caseTag = 0 then D * slabNormalNumerator B d D i else
    if caseTag = 1 ∧ negative then -safeInverseNum B d D row i
      else safeInverseNum B d D row i

/-- The exact integer lower bound of the selected homogeneous row interval. -/
def compressionSlabLower (B : ℕ → ℕ → ℤ) (d : ℕ) (D R E : ℤ) (caseTag : ℕ) : ℤ :=
  if caseTag = 0 then -compressionSlabBadRhs B d D R E else
    if caseTag = 1 then safeInverseDen B d * R - 2 * compressionInverseRowMax B d D * E
      else -(safeInverseDen B d * R + compressionInverseRowMax B d D * E)

/-- The exact integer upper bound of the selected homogeneous row interval. -/
def compressionSlabUpper (B : ℕ → ℕ → ℤ) (d : ℕ) (D R E : ℤ) (caseTag : ℕ) : ℤ :=
  if caseTag = 0 then compressionSlabBadRhs B d D R E
    else safeInverseDen B d * R + compressionInverseRowMax B d D * E

/-- The common ambient target-numerator radius. -/
def compressionSlabRadius (K R : ℤ) : ℤ := 2 * (K + 1) * R

/-- The first largest absolute homogeneous row entry, with the usual zero sentinel at rank zero. -/
def compressionSlabPivot (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ)
    (caseTag row : ℕ) (negative : Bool) : ℕ :=
  argmaxIdx (fun i => |compressionSlabRow B d D caseTag row negative i|) d

/-- A positive-dimensional homogeneous row has an in-range deterministic pivot. -/
theorem compressionSlabPivot_lt (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ)
    (caseTag row : ℕ) (negative : Bool) (hd : 0 < d) :
    compressionSlabPivot B d D caseTag row negative < d := argmaxIdx_lt _ hd

/-- Package the integer fields into the same slab descriptor used by the geometric proof. -/
def compressionSlabData (B : ℕ → ℕ → ℤ) (d : ℕ) (hd : 0 < d)
    (D R E K : ℤ) (caseTag row : ℕ) (negative : Bool) : DiscrepancySlab ℤ d where
  row i := compressionSlabRow B d D caseTag row negative i
  lower := compressionSlabLower B d D R E caseTag
  upper := compressionSlabUpper B d D R E caseTag
  pivot := ⟨compressionSlabPivot B d D caseTag row negative,
    compressionSlabPivot_lt B d D caseTag row negative hd⟩
  radius := compressionSlabRadius K R

/-- The packaged pivot is exactly the least absolute maximum of its integer row. -/
theorem compressionSlabData_firstAbsMax (B : ℕ → ℕ → ℤ) (d : ℕ) (hd : 0 < d)
    (D R E K : ℤ) (caseTag row : ℕ) (negative : Bool) :
    IsFirstAbsMax (compressionSlabData B d hd D R E K caseTag row negative).row
      (compressionSlabData B d hd D R E K caseTag row negative).pivot := by
  change IsFirstAbsMax
    (fun i : Fin d => compressionSlabRow B d D caseTag row negative i)
    ⟨argmaxIdx (fun i => |compressionSlabRow B d D caseTag row negative i|) d, _⟩
  refine ⟨fun i => le_argmaxIdx
    (fun i => |compressionSlabRow B d D caseTag row negative i|) i.isLt, ?_⟩
  intro k hk
  change compressionSlabPivot B d D caseTag row negative ≤ k.val
  by_contra hlt
  have hlt' : k.val < compressionSlabPivot B d D caseTag row negative := by omega
  apply not_of_lt_firstIdx hlt'
  intro i hi
  exact hk ⟨i, hi⟩

end Sandwich
