import SchubertSandwich.Paper.ConditionalExceptionalSpec
import SchubertSandwich.RealAlgebraicSets.ArithmeticGates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # Semicircle charts for exceptional Schubert values

The radial coordinates are unchanged. Each angular coordinate has two rational
semicircle expressions, and a radial face fixes exactly one coordinate.
-/

noncomputable section

namespace Sandwich

open CompactIncidence ConditionalCounting Schubert.FinPermutation RealAlgebraicSets

local notation "d[" n "]" => (2 * (n * n))

/-- The exceptional values in the polar source. -/
def polarExceptionalValues {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (bal : length w = length u + length v) (τ : ℝ) : Set (Fin d[n] → ℝ) :=
  evIm u v w '' (polarParameterInterior (schubertWords u v w))ᶜ ∪
    evIm u v w '' {ω | NearSingular (evImPolarDerivative u v w bal ω) τ}

/-- The exceptional set is precisely the image of the union of the two source loci. -/
theorem polarExceptionalValues_spec {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (bal : length w = length u + length v) (τ : ℝ) :
    polarExceptionalValues u v w bal τ = {t | ∃ ω, evIm u v w ω = t ∧
      (ω ∉ polarParameterInterior (schubertWords u v w) ∨
        ∃ z, ‖z‖ = 1 ∧ ‖evImPolarDerivative u v w bal ω z‖ ≤ τ)} := by
  unfold polarExceptionalValues
  ext t
  simp only [Set.mem_union, Set.mem_image, Set.mem_compl_iff, Set.mem_ofPred_eq, NearSingular]
  aesop

/-- Membership in the closed sup-norm neighborhood of the exceptional set. -/
def NearPolarExceptional {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (bal : length w = length u + length v) (τ : ℝ) (t : Fin d[n] → ℝ) : Prop :=
  ∃ y ∈ polarExceptionalValues u v w bal τ, ‖y - t‖ ≤ τ

/-- A sign choice and an optional fixed radial coordinate for one closed chart. -/
structure TargetChart (n : ℕ) where
  /-- False chooses the right semicircle and true the left semicircle. -/
  negative : Fin d[n] → Bool
  /-- A fixed radial coordinate, with false for zero and true for one. -/
  face : Option ({i : Fin d[n] // i.val < n * (n - 1)} × Bool)

/-- The free coordinates in a whole product chart or one radial face. -/
abbrev TargetChart.Free {n : ℕ} (c : TargetChart n) :=
  {i : Fin d[n] // ∀ face ∈ c.face, i ≠ face.1.val}

/-- The coordinate box in the chart parameter space. -/
def TargetChart.domain {n : ℕ} (c : TargetChart n) : Set (c.Free → ℝ) :=
  {x | ∀ i, x i ∈ Set.Icc (if i.val.val < n * (n - 1) then 0 else -1) 1}

/-- The full coordinate is read from the input or fixed at its radial endpoint. -/
def TargetChart.coordinate {n : ℕ} (c : TargetChart n) (x : c.Free → ℝ)
    (i : Fin d[n]) : ℝ := by
  classical
  exact if h : ∀ face ∈ c.face, i ≠ face.1.val then x ⟨i, h⟩
    else if c.face.any Prod.snd then 1 else 0

/-- The rational real and imaginary parts of a point on the signed semicircle. -/
def rationalSemicircle (negative : Bool) (x : ℝ) : ℝ × ℝ :=
  let sign : ℝ := if negative then -1 else 1
  (sign * ((1 - x ^ 2) / (1 + x ^ 2)), sign * ((2 * x) / (1 + x ^ 2)))

/-- The lifted angle, in turns, of the rational point on the signed semicircle. -/
def rationalSemicircleAngle (negative : Bool) (x : ℝ) : ℝ :=
  Real.arctan x / Real.pi + if negative then 1 / 2 else 0

/-- The lift of a chart point to the radius and angle coordinates of imaginary evaluation. -/
def TargetChart.lift {n : ℕ} (c : TargetChart n) (x : c.Free → ℝ) :
    Fin d[n] → ℝ :=
  fun i => if i.val < n * (n - 1) then c.coordinate x i
    else rationalSemicircleAngle (c.negative i) (c.coordinate x i)

/-- The evaluation map expressed in one chart, with the angle seam extended smoothly. -/
def TargetChart.map {n : ℕ} (c : TargetChart n) (u v w : Equiv.Perm (Fin n))
    (bal : length w = length u + length v) : (c.Free → ℝ) → Fin d[n] → ℝ :=
  schubertCoords u v w bal ∘ c.lift

/-- The infinity norm condition and row bounds on the derivative in one chart. -/
def chartNormal {ι : Type*} [DecidableEq ι] {d : ℕ}
    (f : (ι → ℝ) → Fin d → ℝ) (x : ι → ℝ) (τ : ℝ) (normal : Fin d → ℝ) : Prop :=
  (∀ i, |normal i| ≤ 1) ∧ (∃ i, |normal i| = 1) ∧
    ∀ j : ι, |∑ i, normal i * (fderiv ℝ f x (Pi.single j 1)) i| ≤ (d : ℝ) * τ

/-- A rational program, with references to its input and to earlier gate outputs. -/
structure TargetRationalProgram (ι : Type*) where
  /-- The number of gates. -/
  size : ℕ
  /-- Each gate reads original coordinates or earlier gates. -/
  gate : (i : Fin size) → ArithmeticGate (ι ⊕ Fin i.val)

/-- The value of a gate of a rational program on a given input. -/
def TargetRationalProgram.eval {ι : Type*} (p : TargetRationalProgram ι) (x : ι → ℝ)
    (i : Fin p.size) : ℝ :=
  let wire : ι ⊕ Fin i.val → ℝ := Sum.elim x fun j => p.eval x ⟨j.val, j.isLt.trans i.isLt⟩
  match p.gate i with
  | .constant c => c
  | .add a b => wire a + wire b
  | .sub a b => wire a - wire b
  | .mul a b => wire a * wire b
  | .div a b => wire a / wire b
termination_by i.val
decreasing_by exact Fin.isLt _

/-- Every literal is rational and division uses a positive denominator on the domain. -/
def TargetRationalProgram.Valid {ι : Type*} (p : TargetRationalProgram ι)
    (domain : Set (ι → ℝ)) (literalBits : ℕ) : Prop :=
  ∀ i, match p.gate i with
  | .constant c => ∃ q : ℚ, c = q ∧ q.num.natAbs.size + q.den.size ≤ literalBits
  | .div _ b => ∀ x ∈ domain,
      0 < (Sum.elim x (fun j : Fin i.val => p.eval x ⟨j.val, j.isLt.trans i.isLt⟩)) b
  | _ => True

/-- The semicircle formulas, the angle derivative, and the small rational circuits. -/
def TargetChartRationalCircuits : Prop := by
  classical
  exact (∀ (negative : Bool) x, x ∈ Set.Icc (-1 : ℝ) 1 →
      let angle := rationalSemicircleAngle negative x
      rationalSemicircle negative x = (Real.cos (2 * Real.pi * angle),
        Real.sin (2 * Real.pi * angle)) ∧
      |deriv (rationalSemicircleAngle negative) x| = 1 / (Real.pi * (1 + x ^ 2)) ∧
      1 / (Real.pi * (1 + x ^ 2)) ≤ 1) ∧
    (∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      ∃ (negative : Bool), ∃ t ∈ Set.Icc (-1 : ℝ) 1, rationalSemicircle negative t = (x, y)) ∧
    ∃ C : ℕ, ∀ {n : ℕ}, 2 ≤ n → ∀ (u v w : Equiv.Perm (Fin n))
      (bal : length w = length u + length v) (c : TargetChart n),
      ∃ (p : TargetRationalProgram c.Free)
        (out : Fin d[n] → Fin p.size) (Dout : Fin d[n] → c.Free → Fin p.size),
        p.size ≤ (n + 1) ^ C ∧ p.Valid c.domain ((n + 1) ^ C) ∧
        ∀ x ∈ c.domain, (∀ i, p.eval x (out i) = c.map u v w bal x i) ∧
          ∀ i j, p.eval x (Dout i j) = fderiv ℝ (c.map u v w bal) x (Pi.single j 1) i

end Sandwich
