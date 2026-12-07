import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelPass.Defs

/-! # Tests selection, pass block: the intended register file

`passIdeal D` is the register file the pass block computes on `passInputs D.node D.m D.band`, stated
syntactically: modular words of the arithmetic stages, and the exact gadget values (segment tests
and contour variations of the point records `passPoint D`).
-/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The data of one option. -/
structure PassData where
  /-- The exponent specifying a word length of `2 ^ q`. -/
  q : ℕ
  /-- The degree parameter used in the contour and slope bounds. -/
  d : ℕ
  /-- The binary radius exponent for the center search. -/
  r : ℕ
  /-- The precision exponent for the center and clearance offsets. -/
  c : ℕ
  /-- The polynomial associated with the current split node. -/
  node : GaussianScaledPolynomial
  /-- The signed numerator of the dyadic center. -/
  m : ℤ
  /-- The index of the candidate slope band. -/
  band : ℕ

/-- Modular arithmetic on words with the pass block's chosen bit width. -/
abbrev PassWord (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Bit `b` of a word (`modularBit` without the bound). -/
def passWB {q : ℕ} (v : PassWord q) (b : ℕ) : Bool := v.val.testBit b

/-- Bit `j` of a fraction record. -/
noncomputable def passRB (q : ℕ) (z : GaussianFraction) (j : ℕ) : Bool :=
  if h : j < 3 * 2 ^ q then gaussianFractionRecordBits (q := q) z ⟨j, h⟩ else false

/-- `omega` after unfolding the register positions. -/
macro "pomega" : tactic => `(tactic| ((try simp only [passB1, passB2, passB3, passB4, passB5,
    passB6, passB7, passB8, passB9, passB10, passB11, passB12, passB13, passB14, passB15,
    passB16] at *) <;> omega))

namespace PassData

variable (D : PassData)

/-- The slope denominator is positive even for a zero degree parameter. -/
theorem passD_pos (d : ℕ) : 0 < passD d := by unfold passD; omega
/-- The geometric sampling denominator is positive even for a zero degree parameter. -/
theorem passDen_pos (d : ℕ) : 0 < passDen d := by unfold passDen; omega

/-! ## Points -/

/-- The rational geometric contour radius for this candidate. -/
noncomputable def radius : GaussianFraction :=
  fractionGeometricRadius (passDen D.d) (passDen_pos D.d) (D.c + 3) (passSamples D.d D.r D.c)

/-- The low, high, or midpoint rational slope of the candidate band. -/
def slope (k : ℕ) : GaussianFraction :=
  ⟨if k = 0 then D.band else if k = 1 then D.band + 1 else 2 * D.band + 1, 0,
    if k = 2 then 2 * passD D.d else passD D.d, by split_ifs <;> have := passD_pos D.d <;> omega⟩

/-- Shift the real center by the given integer number of clearance units. -/
def shift (σ : ℤ) : GaussianFraction := ⟨D.m + σ, 0, 2 ^ D.c, Nat.two_pow_pos _⟩

/-- The vertex fraction for an orientation and band slope. -/
noncomputable def vertex (o k : ℕ) : GaussianFraction :=
  fractionSplitVertex (decide (2 ≤ o)) (decide (o % 2 = 1)) (centerFraction D.c D.m) D.radius
    (D.slope k)

/-- Read the center, one of its two clearance offsets, or an addressed triangle vertex. -/
noncomputable def point (p : ℕ) : GaussianFraction :=
  if p = 0 then centerFraction D.c D.m else if p = 1 then D.shift (-1) else if p = 2 then D.shift 1
  else D.vertex ((p - 3) / 3) ((p - 3) % 3)

/-! ## Gadget values -/

/-- Whether the polynomial avoids zero on the addressed test segment. -/
noncomputable def avoidVal (i : ℕ) : Bool :=
  rationalLineAvoidsRoots D.node.value (D.point (passAvoidA i)).value (D.point (passAvoidB i)).value

/-- The contour variation at the selected parameter of a triangle edge. -/
noncomputable def varVal (β t : ℕ) : ℕ :=
  rationalContourVariation D.node.value (D.point (passEdgeA β)).value (D.point (passEdgeB
    β)).value (t : ℚ)

/-! ## Words -/

/-- A modular word containing a center shift, band increment, or center range difference. -/
def w1 (k : ℕ) : PassWord D.q :=
  if k = 0 then (D.m : PassWord D.q) - 1
  else if k = 1 then (D.m : PassWord D.q) - (-1)
  else if k = 2 then (D.band : PassWord D.q) - (-1)
  else if k = 3 then (D.m : PassWord D.q) - ((2 ^ (D.r + D.c) : ℕ) : PassWord D.q)
  else ((2 ^ (2 ^ D.q) - 2 ^ (D.r + D.c) : ℕ) : PassWord D.q) - (D.m : PassWord D.q)

/-- The modular word representing an endpoint variation count. -/
noncomputable def vw (β t : ℕ) : PassWord D.q := ((D.varVal β t : ℕ) : PassWord D.q)

/-- The oriented difference of variation words on one triangle edge. -/
noncomputable def l1 (β : ℕ) : PassWord D.q :=
  if β % 3 = 0 then D.vw β 1 - D.vw β 0 else D.vw β 0 - D.vw β 1

/-- The difference of the first two oriented edge words of a triangle. -/
noncomputable def l2 (τ : ℕ) : PassWord D.q := D.l1 (3 * τ) - D.l1 (3 * τ + 1)

/-- The final signed triangle variation word before the count guard. -/
noncomputable def tw (τ : ℕ) : PassWord D.q := D.l2 τ - D.l1 (3 * τ + 2)

/-- Whether the band word has a nonzero bit. -/
def nzb : Bool := decide (∃ j : Fin (2 ^ D.q), modularBit ((D.band : ℕ) : PassWord D.q) j = true)

/-- Whether the final triangle word has its sign bit clear. -/
noncomputable def g (τ : ℕ) : Bool := !(passWB (D.tw τ) (2 ^ D.q - 1))

/-- The triangle count guard, also testing the band when the first slope is used. -/
noncomputable def h (τ : ℕ) : Bool := if τ < 2 then (D.g τ && D.nzb) else D.g τ

/-- The nonnegative half-count read from a triangle word allowed by its guard. -/
noncomputable def cnt (τ : ℕ) : ℕ := if D.h τ then (D.tw τ).val / 2 else 0

/-- A modular difference of two cone counts or of a balance threshold and a cone count. -/
noncomputable def cw (s : ℕ) : PassWord D.q :=
  if s < 2 then ((D.cnt s : ℕ) : PassWord D.q) - ((D.cnt (2 + s) : ℕ) : PassWord D.q)
  else ((passK D.d : ℕ) : PassWord D.q) - ((D.cnt (2 + s % 2) : ℕ) : PassWord D.q)

/-- Whether the selected cone count comparison word has a nonzero bit. -/
noncomputable def nz (s : ℕ) : Bool := decide (∃ j : Fin (2 ^ D.q), modularBit (D.cw s) j = true)

/-- The addressed failure flag for the center range, segment tests, counts, or balance. -/
noncomputable def y (i : ℕ) : Bool :=
  if i = 0 then !(passWB (D.w1 3) (2 ^ D.q - 1))
  else if i = 1 then !(passWB (D.w1 4) (2 ^ D.q - 1))
  else if i ≤ 10 then !(D.avoidVal (i - 2))
  else if i ≤ 12 then D.nz (i - 11)
  else if i ≤ 14 then passWB (D.cw (2 + (i - 13))) (2 ^ D.q - 1)
  else false

/-- Whether any of the sixteen failure flags is set. -/
noncomputable def orv : Bool := decide (∃ j : Fin 16, D.y j.val = true)

/-! ## Segments -/

/-- Read one packed bit from the shift and range difference words. -/
def seg1 (x : ℕ) : Bool := passWB (D.w1 (x / 2 ^ D.q)) (x % 2 ^ D.q)
/-- Read one packed bit from the triangle vertex fraction records. -/
noncomputable def segV (x : ℕ) : Bool :=
  passRB D.q (D.vertex (x / (3 * 2 ^ D.q) / 3) (x / (3 * 2 ^ D.q) % 3)) (x % (3 * 2 ^ D.q))
/-- Read one packed bit from the edge endpoint variation words. -/
noncomputable def segVar (x : ℕ) : Bool :=
  passWB (D.vw (x / (2 * 2 ^ D.q)) (x % (2 * 2 ^ D.q) / 2 ^ D.q)) (x % 2 ^ D.q)
/-- Read one packed bit from the first oriented edge difference words. -/
noncomputable def segL1 (x : ℕ) : Bool := passWB (D.l1 (x / 2 ^ D.q)) (x % 2 ^ D.q)
/-- Read one packed bit from the partial triangle difference words. -/
noncomputable def segL2 (x : ℕ) : Bool := passWB (D.l2 (x / 2 ^ D.q)) (x % 2 ^ D.q)
/-- Read one packed bit from the final triangle words. -/
noncomputable def segT (x : ℕ) : Bool := passWB (D.tw (x / 2 ^ D.q)) (x % 2 ^ D.q)
/-- Read one packed bit from the guarded cone count words. -/
noncomputable def segCnt (x : ℕ) : Bool :=
  passWB ((D.cnt (x / 2 ^ D.q) : ℕ) : PassWord D.q) (x % 2 ^ D.q)
/-- Read one packed bit from the count comparison words. -/
noncomputable def segCmp (x : ℕ) : Bool := passWB (D.cw (x / 2 ^ D.q)) (x % 2 ^ D.q)

/-- The register file. -/
noncomputable def ideal (i : ℕ) : Bool :=
  if hi : i < scaledPolynomialRecordWidth D.q then scaledPolynomialRecordBits D.node ⟨i, hi⟩
  else if i < scaledPolynomialRecordWidth D.q + 2 ^ D.q then
    passWB ((D.m : PassWord D.q)) (i - scaledPolynomialRecordWidth D.q)
  else if i < passB1 D.q then
    passWB ((D.band : ℕ) : PassWord D.q) (i - scaledPolynomialRecordWidth D.q - 2 ^ D.q)
  else if i < passB2 D.q then D.seg1 (i - passB1 D.q)
  else if i < passB3 D.q then passRB D.q D.radius (i - passB2 D.q)
  else if i < passB4 D.q then D.segV (i - passB3 D.q)
  else if i < passB5 D.q then D.avoidVal (i - passB4 D.q)
  else if i < passB6 D.q then D.segVar (i - passB5 D.q)
  else if i < passB7 D.q then D.segL1 (i - passB6 D.q)
  else if i < passB8 D.q then D.segL2 (i - passB7 D.q)
  else if i < passB9 D.q then D.segT (i - passB8 D.q)
  else if i < passB10 D.q then D.nzb
  else if i < passB11 D.q then D.g (i - passB10 D.q)
  else if i < passB12 D.q then D.h (i - passB11 D.q)
  else if i < passB13 D.q then D.segCnt (i - passB12 D.q)
  else if i < passB14 D.q then D.segCmp (i - passB13 D.q)
  else if i < passB15 D.q then D.nz (i - passB14 D.q)
  else if i < passB16 D.q then D.y (i - passB15 D.q)
  else if i = passB16 D.q then D.orv
  else false

end PassData

end RelativizedClasses
