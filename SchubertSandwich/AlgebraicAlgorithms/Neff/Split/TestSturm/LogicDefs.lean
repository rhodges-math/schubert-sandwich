import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction2.TestStageKit
import SchubertSandwich.AlgebraicAlgorithms.Algebra.PrefixCountSchedule
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignVariationBank

/-! # Tests layer: the Boolean part of one Sturm arm (definitions)

Input: a compact record (`SturmArmData.read`) holding, for every degree slot `j < 2 ^ q`, the bits
`zD j` (`D_j ≠ 0`), `tD j` (`D_j < 0`), `zN t j`, `tN t j` (`N_j(t) ≠ 0`, `< 0`, `t = 0, 1`) and
`tC j k` (`C_{j,k} < 0`), then the head bits `zP t`, `tP t` and the leading sign bit `lc`.
For fixed degrees `a` (head) and `b` (second row) the schedule `sturmLogic q a b` outputs two words:
the sign variations of the two slot vectors `SturmArmData.slot` (`t = 0, 1`).
-/

namespace RelativizedClasses

open Complexity
open scoped BigOperators

/-- A compact remainder row holds six flag bits and one sign bit per cofactor slot. -/
abbrev sturmRowLen (q : ℕ) : ℕ := 2 ^ q + 6
/-- The compact arm input consists of the row blocks and five head bits. -/
abbrev sturmArmLiterals (q : ℕ) : ℕ := 2 ^ q * sturmRowLen q + 5

/-- The Boolean data of one arm. -/
structure SturmArmData where
  /-- Whether the determinant for a candidate remainder degree is nonzero. -/
  zD : ℕ → Bool
  /-- Whether the determinant for a candidate remainder degree is negative. -/
  tD : ℕ → Bool
  /-- Whether a remainder numerator is nonzero at the selected endpoint. -/
  zN : ℕ → ℕ → Bool
  /-- Whether a remainder numerator is negative at the selected endpoint. -/
  tN : ℕ → ℕ → Bool
  /-- Whether an addressed cofactor is negative. -/
  tC : ℕ → ℕ → Bool
  /-- Whether the head polynomial is nonzero at the selected endpoint. -/
  zP : ℕ → Bool
  /-- Whether the head polynomial is negative at the selected endpoint. -/
  tP : ℕ → Bool
  /-- Whether the head polynomial has a negative leading coefficient. -/
  lc : Bool

namespace SturmArmData

/-- The compact record layout. -/
def read (D : SturmArmData) (q w : ℕ) : Bool :=
  if w < 2 ^ q * sturmRowLen q then
    if w % sturmRowLen q = 0 then D.zD (w / sturmRowLen q)
    else if w % sturmRowLen q = 1 then D.tD (w / sturmRowLen q)
    else if w % sturmRowLen q = 2 then D.zN 0 (w / sturmRowLen q)
    else if w % sturmRowLen q = 3 then D.zN 1 (w / sturmRowLen q)
    else if w % sturmRowLen q = 4 then D.tN 0 (w / sturmRowLen q)
    else if w % sturmRowLen q = 5 then D.tN 1 (w / sturmRowLen q)
    else D.tC (w / sturmRowLen q) (w % sturmRowLen q - 6)
  else if w - 2 ^ q * sturmRowLen q = 0 then D.zP 0
  else if w - 2 ^ q * sturmRowLen q = 1 then D.zP 1
  else if w - 2 ^ q * sturmRowLen q = 2 then D.tP 0
  else if w - 2 ^ q * sturmRowLen q = 3 then D.tP 1
  else D.lc

/-- A flagged chain row has degree `j`. -/
def flag (D : SturmArmData) (b j : ℕ) : Bool := decide (j ≤ b) && D.zD j

/-- Some chain row (head at `a`) has degree `m`. -/
def mask (D : SturmArmData) (a b m : ℕ) : Bool := decide (m = a) || D.flag b m

/-- Inputs of the first-passing block `j`. -/
def above (D : SturmArmData) (a b j m : ℕ) : Bool := decide (j < m) && D.mask a b m

/-- `m` is the first masked degree above `j`. -/
def next (D : SturmArmData) (a b j m : ℕ) : Bool :=
  D.above a b j m && !decide (∃ m' < m, D.above a b j m' = true)

/-- Summands of the step parity of block `j` (all one-bit). -/
def stepTerm (D : SturmArmData) (q a b j s : ℕ) : Bool :=
  if s = 0 then D.lc
  else if s = 2 ^ q - 1 then D.tD j
  else decide (j < s ∧ s ≤ a) && D.next a b j s && D.tC j ((b - j) + (a - s))

/-- The parity of the step summands. -/
def stepParity (D : SturmArmData) (q a b j : ℕ) : Bool :=
  decide ((∑ s ∈ Finset.range (2 ^ q), if D.stepTerm q a b j s then 1 else 0) % 2 = 1)

/-- The sign of the step from the predecessor row to the flagged row `j`. -/
def step (D : SturmArmData) (q a b j : ℕ) : Bool := D.flag b j && D.stepParity q a b j

/-- The number of negative steps strictly above slot degree `2 ^ q - 1 - i`. -/
def count (D : SturmArmData) (q a b i : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (2 ^ q), if k < i ∧ D.step q a b (2 ^ q - 1 - k) = true then 1 else 0

/-- Summands of the sign parity of slot `j` at `t`. -/
def posValue (D : SturmArmData) (q a b t j s : ℕ) : ℕ :=
  if j = a then (if s = 0 then (if D.tP t then 1 else 0) else if s = 1 then 1 else 0)
  else if s = 0 then D.count q a b (2 ^ q - 1 - j)
  else if s = 1 then (if D.step q a b j then 1 else 0)
  else if s = 2 then (if D.lc then 1 else 0)
  else if s = 3 then (if D.tD j then 1 else 0)
  else if s = 4 then (if D.tN t j then 1 else 0)
  else if s = 5 then 1 else 0

/-- The positivity bit of slot `j` at `t`. -/
def posParity (D : SturmArmData) (q a b t j : ℕ) : Bool :=
  decide ((∑ s ∈ Finset.range (2 ^ q), D.posValue q a b t j s) % 2 = 1)

/-- Presence of slot `j` at `t`. -/
def present (D : SturmArmData) (a b t j : ℕ) : Bool :=
  if j = a then D.zP t else D.flag b j && D.zN t j

/-- The slot vector at `t`, in decreasing degree. -/
def slot (D : SturmArmData) (q a b t : ℕ) (i : Fin (2 ^ q)) : Option Bool :=
  if D.present a b t (2 ^ q - 1 - i.val) then some (D.posParity q a b t (2 ^ q - 1 - i.val))
    else none

end SturmArmData

/-! ## Positions in the compact record -/

/-- The address of the row determinant's nonzero flag. -/
abbrev sturmPosZD (q j : ℕ) : ℕ := j * sturmRowLen q
/-- The address of the row determinant's negative flag. -/
abbrev sturmPosTD (q j : ℕ) : ℕ := j * sturmRowLen q + 1
/-- The address of the row numerator's nonzero flag at the chosen endpoint. -/
abbrev sturmPosZN (q t j : ℕ) : ℕ := j * sturmRowLen q + (2 + t)
/-- The address of the row numerator's negative flag at the chosen endpoint. -/
abbrev sturmPosTN (q t j : ℕ) : ℕ := j * sturmRowLen q + (4 + t)
/-- The address of the indicated Cramer cofactor's negative flag. -/
abbrev sturmPosTC (q j k : ℕ) : ℕ := j * sturmRowLen q + (6 + k)
/-- The address of the head evaluation's nonzero flag at the chosen endpoint. -/
abbrev sturmPosZP (q t : ℕ) : ℕ := 2 ^ q * sturmRowLen q + t
/-- The address of the head evaluation's negative flag at the chosen endpoint. -/
abbrev sturmPosTP (q t : ℕ) : ℕ := 2 ^ q * sturmRowLen q + (2 + t)
/-- The final compact address holds the leading coefficient's negative flag. -/
abbrev sturmPosLC (q : ℕ) : ℕ := 2 ^ q * sturmRowLen q + 4

/-! ## The stages -/

/-- Block `j` of the first-passing bank reads the masked degrees above `j`. -/
def sturmNextGate (q a b j m : ℕ) : AddressedGate :=
  if j < m then
    if m = a then .constant true
    else if m ≤ b then .copy (sturmPosZD q m) else .constant false
  else .constant false

/-- Find the first present degree above each slot and retain the compact record. -/
abbrev sturmLogic1 (q a b : ℕ) : LayerSchedule :=
  (bitSource (sturmArmLiterals q)).extendWith ((firstPassingSchedule q).replicate (2 ^ q))
    (blockRoute (firstPassingSchedule q).width (firstPassingSchedule q).literalCount
      (sturmNextGate q a b))

/-- Offset of the compact record after stage 1. -/
abbrev sturmOff1 (q : ℕ) : ℕ := 2 ^ q * (firstPassingSchedule q).width

/-- Route a leading, determinant or selected cofactor bit into the step-parity sum. -/
def sturmStepTermGate (q a b j s bit : ℕ) : AddressedGate :=
  if bit = 0 then
    if s = 0 then .copy (sturmOff1 q + sturmPosLC q)
    else if s = 2 ^ q - 1 then .copy (sturmOff1 q + sturmPosTD q j)
    else if j < s ∧ s ≤ a then
      .conj (j * (firstPassingSchedule q).width + s) (sturmOff1 q + sturmPosTC q j ((b - j) +
        (a - s)))
    else .constant false
  else .constant false

/-- Compute each row's negative-step parity by summing its flag terms. -/
abbrev sturmLogic2 (q a b : ℕ) : LayerSchedule :=
  (sturmLogic1 q a b).extendWith ((wordSumSchedule q).replicate (2 ^ q))
    (blockRoute (wordSumSchedule q).width (wordSumSchedule q).literalCount
      (fun j => wordSumRoute q (sturmStepTermGate q a b j)))

/-- Offset of the stage-1 wires after stage 2. -/
abbrev sturmOff2 (q : ℕ) : ℕ := 2 ^ q * (wordSumSchedule q).width

/-- The step bit of row `j`, read `offset` wires after the stage-2 outputs. -/
def sturmStepGate (q b j offset : ℕ) : AddressedGate :=
  if j ≤ b then .conj (offset + (sturmOff2 q + (sturmOff1 q + sturmPosZD q j)))
    (offset + j * (wordSumSchedule q).width)
  else .constant false

/-- Compute the prefix counts of negative steps in descending degree order. -/
abbrev sturmLogic3 (q a b : ℕ) : LayerSchedule :=
  (sturmLogic2 q a b).extendWith (prefixCountSchedule q) (fun i => sturmStepGate q b
    (2 ^ q - 1 - i) 0)

/-- Offset of the stage-2 wires after stage 3. -/
abbrev sturmOff3 (q : ℕ) : ℕ := (prefixCountSchedule q).width

/-- Offset of the compact record after stage 3. -/
abbrev sturmRec3 (q : ℕ) : ℕ := sturmOff3 q + (sturmOff2 q + sturmOff1 q)

/-- Route prefix and sign terms into the positivity sum for the indicated endpoint and row. -/
def sturmPosTermGate (q a b blk s bit : ℕ) : AddressedGate :=
  if blk % 2 ^ q = a then
    if s = 0 ∧ bit = 0 then .copy (sturmRec3 q + sturmPosTP q (blk / 2 ^ q))
    else if s = 1 ∧ bit = 0 then .constant true else .constant false
  else if s = 0 then .copy ((2 ^ q - 1 - blk % 2 ^ q) * (wordSumSchedule q).width + bit)
  else if bit = 0 then
    if s = 1 then sturmStepGate q b (blk % 2 ^ q) (sturmOff3 q)
    else if s = 2 then .copy (sturmRec3 q + sturmPosLC q)
    else if s = 3 then .copy (sturmRec3 q + sturmPosTD q (blk % 2 ^ q))
    else if s = 4 then .copy (sturmRec3 q + sturmPosTN q (blk / 2 ^ q) (blk % 2 ^ q))
    else if s = 5 then .constant true else .constant false
  else .constant false

/-- Compute the positivity parity for every degree slot at both endpoints. -/
abbrev sturmLogic4 (q a b : ℕ) : LayerSchedule :=
  (sturmLogic3 q a b).extendWith ((wordSumSchedule q).replicate (2 * 2 ^ q))
    (blockRoute (wordSumSchedule q).width (wordSumSchedule q).literalCount
      (fun blk => wordSumRoute q (sturmPosTermGate q a b blk)))

/-- Offset of the stage-3 wires after stage 4. -/
abbrev sturmOff4 (q : ℕ) : ℕ := 2 * 2 ^ q * (wordSumSchedule q).width

/-- Offset of the compact record after stage 4. -/
abbrev sturmRec4 (q : ℕ) : ℕ := sturmOff4 q + sturmRec3 q

/-- Check whether the head or remainder row has a nonzero value at the indicated endpoint. -/
def sturmPresentGate (q a b k : ℕ) : AddressedGate :=
  if k % 2 ^ q = a then .copy (sturmRec4 q + sturmPosZP q (k / 2 ^ q))
  else if k % 2 ^ q ≤ b then
    .conj (sturmRec4 q + sturmPosZD q (k % 2 ^ q)) (sturmRec4 q + sturmPosZN q (k / 2 ^ q)
      (k % 2 ^ q))
  else .constant false

/-- Append a presence bit for each endpoint and degree slot. -/
abbrev sturmLogic5 (q a b : ℕ) : LayerSchedule :=
  (sturmLogic4 q a b).extendWith (bitSource (2 * 2 ^ q)) (sturmPresentGate q a b)

/-- Read a presence bit or a masked positivity bit in the descending-degree sign vector. -/
def sturmSignGate (q t w : ℕ) : AddressedGate :=
  if w < 2 ^ q then .copy (t * 2 ^ q + (2 ^ q - 1 - w))
  else .conj (t * 2 ^ q + (2 ^ q - 1 - (w - 2 ^ q)))
    (2 * 2 ^ q + (t * 2 ^ q + (2 ^ q - 1 - (w - 2 ^ q))) * (wordSumSchedule q).width)

/-- The Boolean part of one arm. -/
abbrev sturmLogic (q a b : ℕ) : LayerSchedule :=
  (sturmLogic5 q a b).routeInto ((signVariationSchedule q).replicate 2)
    (blockRoute (signVariationSchedule q).width (signVariationSchedule q).literalCount
      (sturmSignGate q))

end RelativizedClasses
