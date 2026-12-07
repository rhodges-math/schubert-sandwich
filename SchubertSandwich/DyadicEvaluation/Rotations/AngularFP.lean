import SchubertSandwich.DyadicEvaluation.Rotations.AngularIntegers
import Mathlib.Tactic.FinCases

/-!
# Polynomial-time angular derivative outputs

Each derivative component through order two is an integer arithmetic expression in the
Machin and phase integers. A shared polynomial width contains these integers and every
factorial divisor used by their producers.
-/

namespace DyadicEvaluation

open RationalRotations

open Complexity LinearProgramming Encodings

/-- The angular jet width contains both its output budget and its factorial divisors. -/
def angularWidth (a L : ℕ) : ℕ := angularBitBudget a L + arctanWidth (a + 19) + 2

/-- The angular derivative bit budget is computable in polynomial time in unary. -/
theorem angularBitBudget_unary {A L : List Bool → ℕ} (hA : UnaryFn A) (hL : UnaryFn L) :
    UnaryFn fun z => angularBitBudget (A z) (L z) := by
  have hs := hA.add (UnaryFn.const 14)
  have hphase : UnaryFn (fun z => phaseWordWidth (A z + 8) (L z)) :=
    phaseWordWidth_unary (hA.add (UnaryFn.const 8)) hL
  have hpoly : UnaryFn (fun z => 512 * (A z + 14) ^ 2) :=
    ((UnaryFn.const 512).mul (hs.mul hs)).of_eq fun z => by rw [pow_two]
  exact ((hphase.add hpoly).add (UnaryFn.const 3)).of_eq fun _ => rfl

/-- The common angular derivative word width is polynomial-time in unary. -/
theorem angularWidth_unary {A L : List Bool → ℕ} (hA : UnaryFn A) (hL : UnaryFn L) :
    UnaryFn fun z => angularWidth (A z) (L z) :=
  ((angularBitBudget_unary hA hL).add
    (arctanWidth_unary (hA.add (UnaryFn.const 19)))).add (UnaryFn.const 2)

/-- Angular derivative numerators are polynomial-time at any adequate common width. -/
theorem angularNumeratorJet_wordFn (isSin : Bool) {A T W : List Bool → ℕ}
    {P : List Bool → ℤ} (hA : UnaryFn A) (hW : UnaryFn W) (hp : WordFn W P)
    (ht : WordFn W fun z => (T z : ℤ))
    (hwidth : ∀ z, arctanWidth (A z + 19) ≤ W z) :
    WordFn W (fun z => (angularNumeratorJet isSin (P z) (T z) (A z)).value) ∧
      (∀ i, WordFn W fun z => (angularNumeratorJet isSin (P z) (T z) (A z)).first i) ∧
      (∀ i j, WordFn W fun z => (angularNumeratorJet isSin (P z) (T z) (A z)).second i j) := by
  have hP := piNumerator_wordFn (hA.add (UnaryFn.const 13)) hW fun z =>
    (arctanWidth_mono (by omega : A z + 13 ≤ A z + 19)).trans (hwidth z)
  have hD := piDenominator_wordFn (hA.add (UnaryFn.const 13)) hW
  have hS := phaseNumerator_wordFn true (hA.add (UnaryFn.const 8)) hW hp ht
    (fun z => by simpa only [Nat.add_assoc] using hwidth z)
  have hC := phaseNumerator_wordFn false (hA.add (UnaryFn.const 8)) hW hp ht
    (fun z => by simpa only [Nat.add_assoc] using hwidth z)
  have hP2 := hP.pow (UnaryFn.const 2)
  have hD2 := hD.pow (UnaryFn.const 2)
  cases isSin
  · exact ⟨hC.mul hD2, fun _ => (((WordFn.const hW (-2)).mul hP).mul hS).mul hD,
      fun _ _ => ((WordFn.const hW (-4)).mul hP2).mul hC⟩
  · exact ⟨hS.mul hD2, fun _ => (((WordFn.const hW 2).mul hP).mul hC).mul hD,
      fun _ _ => ((WordFn.const hW (-4)).mul hP2).mul hS⟩

/-- The common angular denominator is polynomial-time as a signed word. -/
theorem angularDenominator_wordFn {A T W : List Bool → ℕ} (hA : UnaryFn A)
    (hW : UnaryFn W) (ht : WordFn W fun z => (T z : ℤ)) :
    WordFn W fun z => (angularDenominator (T z) (A z) : ℤ) := by
  have hD := piDenominator_wordFn (hA.add (UnaryFn.const 13)) hW
  have hE := phaseDenominator_wordFn (hA.add (UnaryFn.const 8)) hW ht
  exact ((hD.pow (UnaryFn.const 2)).mul hE).of_eq fun z => by
    simp only [angularDenominator, Nat.cast_mul, Nat.cast_pow]

/-- Selecting an angular derivative order preserves polynomial-time computation. -/
theorem angularComponent_wordFn (isSin : Bool) (order : Fin 3) {A T W : List Bool → ℕ}
    {P : List Bool → ℤ} (hA : UnaryFn A) (hW : UnaryFn W) (hp : WordFn W P)
    (ht : WordFn W fun z => (T z : ℤ))
    (hwidth : ∀ z, arctanWidth (A z + 19) ≤ W z) :
    WordFn W fun z => unaryJetComponent (angularNumeratorJet isSin (P z) (T z) (A z)) order := by
  have h := angularNumeratorJet_wordFn isSin hA hW hp ht hwidth
  fin_cases order
  · exact h.1
  · exact h.2.1 ()
  · exact h.2.2 () ()

private theorem angular_budget_fits {a L : ℕ} {v : ℤ}
    (hv : |v| ≤ (2 : ℤ) ^ angularBitBudget a L) : Fits (angularWidth a L) v := by
  have hpos : (0 : ℤ) < 2 ^ angularBitBudget a L := by positivity
  have hv' : |v| < (2 : ℤ) ^ (angularBitBudget a L + 1) := by
    rw [pow_succ]
    linarith
  exact hv'.trans_le (pow_le_pow_right₀ (by norm_num) (by unfold angularWidth; omega))

/-- Every angular derivative numerator fits the shared signed word width. -/
theorem angularComponent_fits (isSin : Bool) (order : Fin 3) {p : ℤ} {t L : ℕ}
    (hp : |p| ≤ (2 : ℤ) ^ L) (ht : t ≤ 2 ^ L) (a : ℕ) :
    Fits (angularWidth a L) (unaryJetComponent (angularNumeratorJet isSin p t a) order) := by
  have h := angularNumeratorJet_abs_le isSin hp ht a
  fin_cases order
  · exact angular_budget_fits h.1
  · exact angular_budget_fits (h.2.1 ())
  · exact angular_budget_fits (h.2.2 () ())

/-- The angular common denominator fits the shared signed word width. -/
theorem angularDenominator_fits {t L : ℕ} (ht : t ≤ 2 ^ L) (a : ℕ) :
    Fits (angularWidth a L) (angularDenominator t a : ℤ) := by
  apply angular_budget_fits
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℤ) _)]
  exact_mod_cast angularDenominator_le ht a

/-- A signed rational word pair encoding any angular derivative component through order two. -/
def angularJetWords (isSin : Bool) (order : Fin 3) (p : ℤ) (t a L : ℕ) : List Bool :=
  rationalWords (angularWidth a L) (unaryJetComponent (angularNumeratorJet isSin p t a) order)
    (angularDenominator t a)


/-- Angular derivative outputs are polynomial-time in their fixed-width inputs. -/
theorem angularJetWords_mem_FP (isSin : Bool) (order : Fin 3) {A T L : List Bool → ℕ}
    {P : List Bool → ℤ} (hA : UnaryFn A) (hL : UnaryFn L)
    (hp : WordFn (fun z => angularWidth (A z) (L z)) P)
    (ht : WordFn (fun z => angularWidth (A z) (L z)) fun z => (T z : ℤ)) :
    (fun z => angularJetWords isSin order (P z) (T z) (A z) (L z)) ∈ FP := by
  have hW := angularWidth_unary hA hL
  exact rationalWords_mem_FP (angularComponent_wordFn isSin order hA hW hp ht
    (fun z => by unfold angularWidth; omega)) (angularDenominator_wordFn hA hW ht)

/-- Decoding an angular derivative output recovers its certified rational component. -/
theorem angularJetWords_value (isSin : Bool) (order : Fin 3) {p : ℤ} {t L : ℕ}
    (ht0 : 0 < t) (hp : |p| ≤ (2 : ℤ) ^ L) (ht : t ≤ 2 ^ L) (a : ℕ) :
    rationalWordValue (angularWidth a L) (angularJetWords isSin order p t a L) =
      unaryJetComponent (if isSin then angularSinJet ((p : ℚ) / t) a
        else angularCosJet ((p : ℚ) / t) a) order := by
  rw [angularJetWords, rationalWords_value (angularComponent_fits isSin order hp ht a)
    (angularDenominator_fits ht a)]
  have h := congrArg (fun J => unaryJetComponent J order)
    (angularNumeratorJet_div_denominator isSin p ht0 a)
  fin_cases order <;>
    simpa only [unaryJetComponent, jetComponent, SecondJet.map, Int.cast_natCast] using h

/-- Decoded angular outputs approximate the corresponding real derivative by binary precision. -/
theorem angularJetWords_error (isSin : Bool) (order : Fin 3) {p : ℤ} {t L : ℕ}
    (ht0 : 0 < t) (hp : |p| ≤ (2 : ℤ) ^ L) (ht : t ≤ 2 ^ L)
    (hθ : |(((p : ℚ) / t : ℚ) : ℝ)| ≤ 1) (a : ℕ) :
    |(rationalWordValue (angularWidth a L) (angularJetWords isSin order p t a L) : ℝ) -
      unaryJetComponent (secondJet (fun _ : Unit => (1 : ℝ))
        (fun y : ℝ => if isSin then Real.sin (2 * Real.pi * y)
          else Real.cos (2 * Real.pi * y)) (((p : ℚ) / t : ℚ) : ℝ)) order| ≤
      (1 / 2 : ℝ) ^ a := by
  rw [angularJetWords_value isSin order ht0 hp ht a]
  cases isSin
  · have h := angularCosJet_error ((p : ℚ) / t) hθ a
    fin_cases order
    · exact h.1
    · exact h.2.1 ()
    · exact h.2.2 () ()
  · have h := angularSinJet_error ((p : ℚ) / t) hθ a
    fin_cases order
    · exact h.1
    · exact h.2.1 ()
    · exact h.2.2 () ()

/-- Both full-turn trigonometric jets through order two are polynomial time and
accurate at finite binary arguments. Real and imaginary coordinates of either
sign of the complex phase use these jets, with a sign change on the sine. -/
theorem angularJetWords_spec :
    (∀ (isSin : Bool) (order : Fin 3) {A T L : List Bool → ℕ} {P : List Bool → ℤ},
      UnaryFn A → UnaryFn L →
      WordFn (fun z => angularWidth (A z) (L z)) P →
      WordFn (fun z => angularWidth (A z) (L z)) (fun z => (T z : ℤ)) →
      (fun z => angularJetWords isSin order (P z) (T z) (A z) (L z)) ∈ FP) ∧
    ∀ (isSin : Bool) (order : Fin 3) (p : ℤ) (b a L : ℕ),
      |p| ≤ (2 : ℤ) ^ L → b ≤ L → |(((p : ℚ) / (((2 : ℕ) ^ b : ℕ) : ℚ) : ℚ) : ℝ)| ≤ 1 →
      |(rationalWordValue (angularWidth a L) (angularJetWords isSin order p (2 ^ b) a L) : ℝ) -
        unaryJetComponent (secondJet (fun _ : Unit => (1 : ℝ))
          (fun y : ℝ => if isSin then Real.sin (2 * Real.pi * y)
            else Real.cos (2 * Real.pi * y)) (((p : ℚ) / (((2 : ℕ) ^ b : ℕ) : ℚ) : ℚ) : ℝ)) order| ≤
        (1 / 2 : ℝ) ^ a := by
  refine ⟨fun isSin order _ _ _ _ => angularJetWords_mem_FP isSin order, ?_⟩
  intro isSin order p b a L hp hb hθ
  exact angularJetWords_error isSin order (by positivity) hp
    (Nat.pow_le_pow_right (by norm_num) hb) hθ a

end DyadicEvaluation
