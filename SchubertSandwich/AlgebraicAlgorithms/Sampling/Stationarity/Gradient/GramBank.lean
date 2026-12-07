import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Polynomial.ProductInt
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Gradient.Bank

/-! # The Gram product and its inactive identity in physical coefficient registers -/

namespace RelativizedClasses

open Complexity

/-- Read one valid cell of a padded square using the specified source cell address. -/
def gradientGramSquareLoad (q rows cols : ℕ) (cell : ℕ → ℕ → ℕ) (wire : ℕ) : AddressedGate :=
  let p := stationarityGradientPrefix q
  let entry := wire / p
  let row := entry / 2 ^ q
  let col := entry % 2 ^ q
  if row < rows ∧ col < cols then .copy (cell row col * p + wire % p)
  else .constant false

/-- Store gradients in the first square and their transpose in the second. -/
def gradientGramProductLoad (q rows cols wire : ℕ) : AddressedGate :=
  let p := stationarityGradientPrefix q
  if wire < p * p then gradientGramSquareLoad q rows cols (fun i j => i * cols + j) wire
  else gradientGramSquareLoad q cols rows (fun i j => j * cols + i) (wire - p * p)

/-- Both matrix operands come from the same bank of spatial partials. -/
abbrev gradientGramProduct (S : LayerSchedule) (q rows cols : ℕ) : LayerSchedule :=
  S.routeInto (polynomialMatrixProductSchedule q rows cols rows)
    (gradientGramProductLoad q rows cols)

/-- Only an unused diagonal entry receives a constant correction. -/
abbrev gradientGramInactive (rows : ℕ) (active : ℕ → Bool) (entry : ℕ) : Prop :=
  entry / rows = entry % rows ∧ active (entry / rows) = false

/-- The correction operand can set just the low bit of the constant word. -/
def gradientGramCorrectionLoad (q rows : ℕ) (active : ℕ → Bool) (wire : ℕ) : AddressedGate :=
  let p := stationarityGradientPrefix q
  let W := (densePolynomialLinearOp q false).width
  let entry := wire / W
  let offset := wire % W
  if offset < p then .copy (entry * (densePolynomialSumBank q q).width + offset)
  else .constant (decide (offset = p ∧ gradientGramInactive rows active entry))

/-- Correct the constant term and return a compact row-major matrix of prefixes. -/
abbrev gradientGramBank (S : LayerSchedule) (q rows cols : ℕ) (active : ℕ → Bool) :
    LayerSchedule :=
  let A := densePolynomialLinearOp q false
  ((gradientGramProduct S q rows cols).routeInto (A.replicate (rows * rows))
    (gradientGramCorrectionLoad q rows active)).routeInto
      (bitSource (rows * rows * stationarityGradientPrefix q)) (stationarityGradientStore q A.width)

private theorem gradientGramProductLoad_directory {q rows cols : List Bool → ℕ}
    (hq : UnaryFn q) (hr : DirectoryNat rows) (hc : DirectoryNat cols) :
    DirectoryRouter (fun x _ wire => gradientGramProductLoad (q x) (rows x) (cols x) wire) := by
  intro shape layer wire hs _ hi
  let N := DirectoryNat.twoPow (hq.comp hs)
  let P := N.mul N
  let square := P.mul P
  let R := hr.comp hs
  let C := hc.comp hs
  let l := hi.div P
  let rPos := hi.sub square
  let r := rPos.div P
  let R₁ := l.div N
  let C₁ := l.mod N
  let R₂ := r.mod N
  let C₂ := r.div N
  exact .branch (hi.lt square)
    (.branch ((R₁.lt R).and (C₁.lt C)) (.copy ((((R₁.mul C).add C₁).mul P).add (hi.mod P)))
      (.constant false))
    (.branch ((C₂.lt C).and (R₂.lt R)) (.copy ((((R₂.mul C).add C₂).mul P).add (rPos.mod P)))
      (.constant false))

/-- The matrix product and the sparsely supported correction have indexed directories. -/
theorem gradientGramBank_directory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q rows cols : List Bool → ℕ} (hq : UnaryFn q) (hr : DirectoryNat rows) (hc : DirectoryNat cols)
    {active : List Bool → ℕ → Bool}
    (hInactive : ∀ {shape : List Bool → List Bool} {i : List Bool → ℕ},
      shape ∈ FP → DirectoryNat i → FPPred (fun x => active (shape x) (i x) = false)) :
    LayerDirectory (fun x => gradientGramBank (S x) (q x) (rows x) (cols x) (active x)) := by
  let N := DirectoryNat.twoPow hq
  let P := N.mul N
  let A := densePolynomialLinearOpDirectory hq false
  let sum := densePolynomialSumBankDirectory hq hq
  have hRaw : LayerDirectory (fun x => gradientGramProduct (S x) (q x) (rows x) (cols x)) :=
    hS.routeInto (polynomialMatrixProductDirectory hq hr hc hr)
      (gradientGramProductLoad_directory hq hr hc)
  have hAdd : DirectoryRouter (fun x _ wire => gradientGramCorrectionLoad (q x) (rows x)
      (active x) wire) := by
    intro shape layer wire hs _ hi
    let W := A.width.comp hs
    let p := P.comp hs
    let rows' := hr.comp hs
    let entry := hi.div W
    let off := hi.mod W
    let a := entry.div rows'
    let b := entry.mod rows'
    let old := (entry.mul (sum.width.comp hs)).add off
    exact .branch (off.lt p) (.copy old)
      (.test ((off.eq p).and ((a.eq b).and (hInactive hs a))))
  have hOut : DirectoryRouter (fun x _ wire =>
      stationarityGradientStore (q x) (densePolynomialLinearOp (q x) false).width wire) := by
    intro shape layer wire hs _ hi
    let p := P.comp hs
    exact .copy (((hi.div p).mul (A.width.comp hs)).add (hi.mod p))
  let entries := hr.mul hr
  exact (hRaw.routeInto (A.replicate entries) hAdd).routeInto
    (LayerDirectory.source (entries.mul P)) hOut

end RelativizedClasses
