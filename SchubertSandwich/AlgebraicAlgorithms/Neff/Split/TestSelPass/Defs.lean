import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelPass.Kit
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.VertexSchedule
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.GeometricRadiusSchedule
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.PrimitiveDirs
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Bounds.FractionContourWidth

/-! # Tests selection, pass block: the schedule

Register file (`N = 2 ^ q`, `W` the node record width, `F = 3 N`):

* `[0, W)` node record, `W` center numerator word `m`, `W + N` band word;
* `b1`: words `m - 1`, `m + 1`, `band + 1`, `m - 2^(r+c)`, `-2^(r+c) - m`;
* `b2`: the contour radius record; `b3`: the twelve vertex records `(o, k)` at `b3 + (3 o + k) F`
  (`o = 2 right + upper`, slopes `k = 0, 1, 2` = low, high, mid);
* `b4`: nine segment test bits; `b5`: eighteen variation word pairs (triangle `τ = 2 k + side`,
  edge `e`, block `3 τ + e`);
* `b6, b7, b8`: the partial differences and the triangle words `T τ`;
* `b9`: band nonzero; `b10, b11`: count guards; `b12`: the six cone counts; `b13`: comparison words;
* `b14`: count differences nonzero; `b15`: negated pass conditions; `b16`: their disjunction.
-/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-! ## Constants and positions -/

/-- The band denominator `d (2 d + 1)` (kept positive for `d = 0`). -/
def passD (d : ℕ) : ℕ := d * (2 * d + 1) - 1 + 1

/-- The panel denominator `64 d ^ 2` (kept positive for `d = 0`). -/
def passDen (d : ℕ) : ℕ := 64 * d ^ 2 - 1 + 1

/-- The number of geometric samples. -/
def passSamples (d r c : ℕ) : ℕ := 64 * d ^ 2 * (c + 3 + (r + 2))

/-- The balance threshold: `24 x ≤ 23 d ↔ x ≤ passK d`. -/
def passK (d : ℕ) : ℕ := 23 * d / 24

section Positions
variable (q : ℕ)
/-- Start of the shift and range difference words. -/
abbrev passB1 : ℕ := scaledPolynomialRecordWidth q + 2 * 2 ^ q
/-- Start of the contour radius record. -/
abbrev passB2 : ℕ := passB1 q + 5 * 2 ^ q
/-- Start of the triangle vertex records. -/
abbrev passB3 : ℕ := passB2 q + 3 * 2 ^ q
/-- Start of the segment avoidance flags. -/
abbrev passB4 : ℕ := passB3 q + 12 * (3 * 2 ^ q)
/-- Start of the pairs of edge variation words. -/
abbrev passB5 : ℕ := passB4 q + 9
/-- Start of the oriented edge difference words. -/
abbrev passB6 : ℕ := passB5 q + 36 * 2 ^ q
/-- Start of the partial triangle differences. -/
abbrev passB7 : ℕ := passB6 q + 18 * 2 ^ q
/-- Start of the final triangle words. -/
abbrev passB8 : ℕ := passB7 q + 6 * 2 ^ q
/-- Start of the nonzero band flag. -/
abbrev passB9 : ℕ := passB8 q + 6 * 2 ^ q
/-- Start of the triangle nonnegativity flags. -/
abbrev passB10 : ℕ := passB9 q + 1
/-- Start of the count guards. -/
abbrev passB11 : ℕ := passB10 q + 6
/-- Start of the guarded cone counts. -/
abbrev passB12 : ℕ := passB11 q + 6
/-- Start of the count comparison words. -/
abbrev passB13 : ℕ := passB12 q + 6 * 2 ^ q
/-- Start of the count difference flags. -/
abbrev passB14 : ℕ := passB13 q + 4 * 2 ^ q
/-- Start of the individual pass failure flags. -/
abbrev passB15 : ℕ := passB14 q + 2
/-- Start of the combined failure flag. -/
abbrev passB16 : ℕ := passB15 q + 16
end Positions

/-! ## Gates -/

/-- Bit `j` of point record `p`: `0` center, `1` center - δ, `2` center + δ, `3 + 3 o + k`
vertex. -/
def passPointGate (q c p j : ℕ) : AddressedGate :=
  if p ≤ 2 then
    if j < 2 ^ q then
      (if p = 0 then .copy (scaledPolynomialRecordWidth q + j)
        else if p = 1 then .copy (passB1 q + j) else .copy (passB1 q + 2 ^ q + j))
    else if j < 2 * 2 ^ q then .constant false
    else .constant (decide (j - 2 * 2 ^ q = c))
  else .copy (passB3 q + (p - 3) * (3 * 2 ^ q) + j)

/-- Bit `j` of slope record `k`. -/
def passSlopeGate (q d k j : ℕ) : AddressedGate :=
  if j < 2 ^ q then
    (if k = 0 then .copy (scaledPolynomialRecordWidth q + 2 ^ q + j)
      else if k = 1 then .copy (passB1 q + 2 * 2 ^ q + j)
      else if j = 0 then .constant true
      else .copy (scaledPolynomialRecordWidth q + 2 ^ q + (j - 1)))
  else if j < 2 * 2 ^ q then .constant false
  else .constant ((if k = 2 then 2 * passD d else passD d).testBit (j - 2 * 2 ^ q))

/-- Literal `j` of a line gadget on the points `a`, `b`. -/
def passLineGate (q c a b j : ℕ) : AddressedGate :=
  if j < scaledPolynomialRecordWidth q then .copy j
  else if j < scaledPolynomialRecordWidth q + 3 * 2 ^ q then
    passPointGate q c a (j - scaledPolynomialRecordWidth q)
  else passPointGate q c b (j - scaledPolynomialRecordWidth q - 3 * 2 ^ q)

/-- The two points of segment test `i`: the clearance segment, then the rays at low and high. -/
def passAvoidA (i : ℕ) : ℕ := if i = 0 then 1 else 0
/-- The second point index for the selected contour segment test. -/
def passAvoidB (i : ℕ) : ℕ := if i = 0 then 2 else if i ≤ 4 then 3 + 3 * (i - 1) else 4 + 3 *
    (i - 5)

/-- The second and third triangle vertices of triangle `τ = 2 k + side`. -/
def passTriB (τ : ℕ) : ℕ := 3 + 3 * (τ % 2 + 1) + τ / 2
/-- The third vertex index of a left or right triangle at the selected slope. -/
def passTriC (τ : ℕ) : ℕ := 3 + 9 * (τ % 2) + τ / 2

/-- The two points of edge `β = 3 τ + e`. -/
def passEdgeA (β : ℕ) : ℕ :=
  if β % 3 = 0 then 0 else if β % 3 = 1 then passTriB (β / 3) else passTriC (β / 3)
/-- The terminal point index of the addressed edge, with the final edge returning to the center. -/
def passEdgeB (β : ℕ) : ℕ :=
  if β % 3 = 0 then passTriB (β / 3) else if β % 3 = 1 then passTriC (β / 3) else 0

/-- Operands of the first subtraction bank. -/
def passSub1Gate (q r c b j : ℕ) : AddressedGate :=
  if j < 2 ^ q then
    (if b = 2 then .copy (scaledPolynomialRecordWidth q + 2 ^ q + j)
      else if b = 4 then .constant (decide (r + c ≤ j))
      else .copy (scaledPolynomialRecordWidth q + j))
  else
    (if b = 0 then .constant (decide (j - 2 ^ q = 0))
      else if b = 1 ∨ b = 2 then .constant true
      else if b = 3 then .constant (decide (j - 2 ^ q = r + c))
      else .copy (scaledPolynomialRecordWidth q + (j - 2 ^ q)))

/-- Operands of a vertex block `k`: center, radius, slope. -/
def passVertexGate (q d c k j : ℕ) : AddressedGate :=
  if j < 3 * 2 ^ q then passPointGate q c 0 j
  else if j < 2 * (3 * 2 ^ q) then .copy (passB2 q + (j - 3 * 2 ^ q))
  else passSlopeGate q d k (j - 2 * (3 * 2 ^ q))

/-- First differences: `v1 - v0` for edge `0`, `v0 - v1` for edges `1, 2`. -/
def passL1Gate (q β j : ℕ) : AddressedGate :=
  if j < 2 ^ q then .copy (passB5 q + β * (2 * 2 ^ q) + (if β % 3 = 0 then 2 ^ q else 0) + j)
  else .copy (passB5 q + β * (2 * 2 ^ q) + (if β % 3 = 0 then 0 else 2 ^ q) + (j - 2 ^ q))

/-- Route the first two edge differences into the next triangle subtraction. -/
def passL2Gate (q τ j : ℕ) : AddressedGate :=
  if j < 2 ^ q then .copy (passB6 q + 3 * τ * 2 ^ q + j)
  else .copy (passB6 q + (3 * τ + 1) * 2 ^ q + (j - 2 ^ q))

/-- Route the partial triangle difference and the final edge difference into the last
subtraction. -/
def passTGate (q τ j : ℕ) : AddressedGate :=
  if j < 2 ^ q then .copy (passB7 q + τ * 2 ^ q + j)
  else .copy (passB6 q + (3 * τ + 2) * 2 ^ q + (j - 2 ^ q))

/-- Require a nonzero band for the first two cone counts and preserve the other count guards. -/
def passHGate (q i : ℕ) : AddressedGate :=
  if i < 2 then .conj (passB10 q + i) (passB9 q) else .copy (passB10 q + i)

/-- Read a guarded cone count by dropping the low bit of its triangle word. -/
def passCountGate (q i : ℕ) : AddressedGate :=
  if i % 2 ^ q + 1 < 2 ^ q then
    .conj (passB11 q + i / 2 ^ q) (passB8 q + i / 2 ^ q * 2 ^ q + (i % 2 ^ q + 1))
  else .constant false

/-- Route two cone counts or a balance threshold and a cone count into a comparison. -/
def passCmpGate (q d s j : ℕ) : AddressedGate :=
  if j < 2 ^ q then
    (if s < 2 then .copy (passB12 q + s * 2 ^ q + j) else .constant ((passK d).testBit j))
  else .copy (passB12 q + (2 + s % 2) * 2 ^ q + (j - 2 ^ q))

/-- Read one failure flag for the center range, contour avoidance, or cone counts and balance. -/
def passYGate (q i : ℕ) : AddressedGate :=
  if i = 0 then .neg (passB1 q + 3 * 2 ^ q + (2 ^ q - 1))
  else if i = 1 then .neg (passB1 q + 4 * 2 ^ q + (2 ^ q - 1))
  else if i ≤ 10 then .neg (passB4 q + (i - 2))
  else if i ≤ 12 then .copy (passB14 q + (i - 11))
  else if i ≤ 14 then .copy (passB13 q + (2 + (i - 13)) * 2 ^ q + (2 ^ q - 1))
  else .constant false

/-- Route the pass flag, center fraction, band, and two cone counts to the output record. -/
def passOutGate (q c j : ℕ) : AddressedGate :=
  if j = 0 then .neg (passB16 q)
  else if j < 1 + 3 * 2 ^ q then passPointGate q c 0 (j - 1)
  else if j < 1 + 3 * 2 ^ q + 2 ^ q then
    .copy (scaledPolynomialRecordWidth q + 2 ^ q + (j - 1 - 3 * 2 ^ q))
  else if j < 1 + 3 * 2 ^ q + 2 * 2 ^ q then
    .copy (passB12 q + 4 * 2 ^ q + (j - 1 - 3 * 2 ^ q - 2 ^ q))
  else .copy (passB12 q + 5 * 2 ^ q + (j - 1 - 3 * 2 ^ q - 2 * 2 ^ q))

/-! ## Component schedules -/

/-- Subtraction of two modular words at the pass test's word width. -/
abbrev passSub (q : ℕ) : LayerSchedule := wordSubtractSchedule q

/-- Compute a triangle vertex for the selected horizontal and vertical orientation. -/
abbrev passVert (q o : ℕ) : LayerSchedule :=
  fractionSplitVertexSchedule q (decide (2 ≤ o)) (decide (o % 2 = 1))

/-- Compute the rational contour radius from the degree and precision parameters. -/
abbrev passRad (q d r c : ℕ) : LayerSchedule :=
  fractionGeometricRadiusSchedule q q (passDen d) (c + 3) (passSamples d r c)

/-! ## Stages -/

section Stages
variable (avoid variation : ℕ → ℕ → LayerSchedule) (q d r c : ℕ)

/-- Expose the packed polynomial, center numerator, and band as input registers. -/
def passS0 : LayerSchedule := bitSource (scaledPolynomialRecordWidth q + 2 * 2 ^ q)

/-- Compute the center shifts, next band value, and signed center range differences. -/
def passS1 : LayerSchedule :=
  regStage (passS0 q) (passB1 q) ((passSub q).replicate 5)
    (bankRoute (passSub q) (passSub1Gate q r c)) (passB2 q) (bankGather (passSub q).width (2 ^ q))

/-- Append the rational contour radius to the retained input registers. -/
def passS2 : LayerSchedule :=
  regStage (passS1 q r c) (passB2 q) (passRad q d r c) (fun _ => .constant false) (passB3 q) id

/-- Vertex stage `o` (`o < 4`). -/
def passSV : ℕ → LayerSchedule
  | 0 => passS2 q d r c
  | o + 1 => regStage (passSV o) (passB3 q + o * (3 * (3 * 2 ^ q))) ((passVert q o).replicate 3)
      (bankRoute (passVert q o) (passVertexGate q d c))
      (passB3 q + (o + 1) * (3 * (3 * 2 ^ q))) (bankGather (passVert q o).width (3 * 2 ^ q))

/-- Evaluate the nine contour segment avoidance tests in parallel. -/
def passS7 : LayerSchedule :=
  regStage (passSV q d r c 4) (passB4 q) ((avoid q d).replicate 9)
    (bankRoute (avoid q d) (fun i j => passLineGate q c (passAvoidA i) (passAvoidB i) j))
    (passB5 q) (bankGather (avoid q d).width 1)

/-- Evaluate the contour variation words at both ends of each of the eighteen edges. -/
def passS8 : LayerSchedule :=
  regStage (passS7 avoid q d r c) (passB5 q) ((variation q d).replicate 18)
    (bankRoute (variation q d) (fun β j => passLineGate q c (passEdgeA β) (passEdgeB β) j))
    (passB6 q) (bankGather (variation q d).width (2 * 2 ^ q))

/-- Compute the first oriented difference of variation words for each triangle edge. -/
def passS9 : LayerSchedule :=
  regStage (passS8 avoid variation q d r c) (passB6 q) ((passSub q).replicate 18)
    (bankRoute (passSub q) (passL1Gate q)) (passB7 q) (bankGather (passSub q).width (2 ^ q))

/-- Subtract the first two oriented edge words for each triangle. -/
def passS10 : LayerSchedule :=
  regStage (passS9 avoid variation q d r c) (passB7 q) ((passSub q).replicate 6)
    (bankRoute (passSub q) (passL2Gate q)) (passB8 q) (bankGather (passSub q).width (2 ^ q))

/-- Subtract the third edge word to obtain the triangle variation word. -/
def passS11 : LayerSchedule :=
  regStage (passS10 avoid variation q d r c) (passB8 q) ((passSub q).replicate 6)
    (bankRoute (passSub q) (passTGate q)) (passB9 q) (bankGather (passSub q).width (2 ^ q))

/-- Test whether the band word has any nonzero bit. -/
def passS12 : LayerSchedule :=
  regStage (passS11 avoid variation q d r c) (passB9 q) (balancedDisjunction q)
    (fun j => .copy (scaledPolynomialRecordWidth q + 2 ^ q + j)) (passB10 q) (fun _ => 0)

/-- Read the sign of each triangle word to test nonnegativity. -/
def passS13 : LayerSchedule :=
  regStage (passS12 avoid variation q d r c) (passB10 q) (bitSource 6)
    (fun i => .neg (passB8 q + i * 2 ^ q + (2 ^ q - 1))) (passB11 q) id

/-- Apply the nonzero band condition to the corresponding triangle sign guards. -/
def passS14 : LayerSchedule :=
  regStage (passS13 avoid variation q d r c) (passB11 q) (bitSource 6) (passHGate q) (passB12 q) id

/-- Turn guarded triangle variation words into cone counts. -/
def passS15 : LayerSchedule :=
  regStage (passS14 avoid variation q d r c) (passB12 q) (bitSource (6 * 2 ^ q)) (passCountGate q)
    (passB13 q) id

/-- Compute count differences across slopes and against the balance threshold. -/
def passS16 : LayerSchedule :=
  regStage (passS15 avoid variation q d r c) (passB13 q) ((passSub q).replicate 4)
    (bankRoute (passSub q) (passCmpGate q d)) (passB14 q) (bankGather (passSub q).width (2 ^ q))

/-- Test whether either of the first two count differences is nonzero. -/
def passS17 : LayerSchedule :=
  regStage (passS16 avoid variation q d r c) (passB14 q) ((balancedDisjunction q).replicate 2)
    (bankRoute (balancedDisjunction q) (fun s j => .copy (passB13 q + s * 2 ^ q + j))) (passB15 q)
    (bankGather (balancedDisjunction q).width 1)

/-- Collect the center, avoidance, count comparison, and balance failure flags. -/
def passS18 : LayerSchedule :=
  regStage (passS17 avoid variation q d r c) (passB15 q) (bitSource 16) (passYGate q) (passB16 q) id

/-- Combine the failure flags into one Boolean value. -/
def passS19 : LayerSchedule :=
  regStage (passS18 avoid variation q d r c) (passB16 q) (balancedDisjunction 4)
    (fun i => .copy (passB15 q + i)) (passB16 q + 1) (fun _ => 0)

/-- The pass block. -/
def passBlock : LayerSchedule :=
  (passS19 avoid variation q d r c).routeInto (bitSource (neffSelectionWidth q)) (passOutGate q c)

end Stages

/-- The word bound required by the pass block. -/
def passEndBits (d r c : ℕ) : ℕ :=
  ((r + c + 5) + ((c + 3) + (passDen d + 1) * passSamples d r c) + 1) +
    (((c + 3) + (passDen d + 1) * passSamples d r c) + (4 * d + 4)) + 1

/-- The word budget covering endpoint values, line tests, contour samples, and count arithmetic. -/
def passBits (lbits : ℕ → ℕ → ℕ → ℕ) (d r c w : ℕ) : ℕ :=
  lbits d w (passEndBits d r c) + passSamples d r c + 4 * d + r + c + 16

end RelativizedClasses

namespace RelativizedClasses
example (q o : ℕ) : (passVert q o).literalCount = 3 * (3 * 2 ^ q) := rfl
example (q d r c : ℕ) : (passRad q d r c).literalCount = 0 := rfl
example (q : ℕ) : (passSub q).literalCount = 2 * 2 ^ q := rfl
example (q : ℕ) : (passSub q).resultCount = 2 ^ q := rfl
example (q o : ℕ) : (passVert q o).resultCount = 3 * 2 ^ q := rfl
example (q d r c : ℕ) : (passRad q d r c).resultCount = 3 * 2 ^ q := rfl
end RelativizedClasses
