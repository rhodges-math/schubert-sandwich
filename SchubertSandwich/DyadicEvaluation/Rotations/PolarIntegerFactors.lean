import SchubertSandwich.DyadicEvaluation.RadialFP
import SchubertSandwich.DyadicEvaluation.Rotations.AngularFP
import SchubertSandwich.DyadicEvaluation.Rotations.PolarProducts
import SchubertSandwich.DyadicEvaluation.Arithmetic.IntegerJets

/-!
# Integer numerator arrays for polar scalar factors

The radial and angular integer arrays lift to the two polar coordinate directions without
changing their common denominators. Their integer product therefore clears every derivative
component of the off-diagonal polar entry with one common denominator.
-/

namespace DyadicEvaluation

open RationalRotations

open Complexity LinearProgramming

/-- The integer radial derivative array in both polar directions. -/
def polarRadialNumeratorJet (isU : Bool) (p : ℤ) (t : ℕ) : SecondJet (Fin 2) ℤ :=
  liftUnaryJet (polarRadialCoeff ℤ) (radialNumeratorJet isU p t)

/-- The integer angular derivative array in both polar directions. -/
def polarAngularNumeratorJet (isSin : Bool) (p : ℤ) (t a : ℕ) : SecondJet (Fin 2) ℤ :=
  liftUnaryJet (polarAngularCoeff ℤ) (angularNumeratorJet isSin p t a)

/-- Dividing the lifted radial integers recovers the rational polar radial jet. -/
theorem polarRadialNumeratorJet_div_denominator (isU : Bool) (p : ℤ) {t : ℕ}
    (ht : 0 < t) :
    (polarRadialNumeratorJet isU p t).map
      (fun n => (n : ℚ) / (radialCommonDenominator p t : ℚ)) =
        polarRadialJet isU ((p : ℚ) / t) := by
  have ht0 : (t : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ht
  change ((liftUnaryJet (polarRadialCoeff ℤ) _).map (Int.castRingHom ℚ)).map
    (fun x => x / (radialCommonDenominator p t : ℚ)) = _
  rw [liftUnaryJet_map, liftUnaryJet_quotient]
  simp only [polarRadialCoeff_map]
  rw [SecondJet.map_map]
  change liftUnaryJet (polarRadialCoeff ℚ) ((radialNumeratorJet isU p t).map
    (fun n : ℤ => (n : ℚ) / (radialCommonDenominator p t : ℚ))) = _
  rw [radialNumeratorJet_div_denominator isU p t ht0]
  rfl

/-- Dividing the lifted angular integers recovers the rational polar angular jet. -/
theorem polarAngularNumeratorJet_div_denominator (isSin : Bool) (p : ℤ) {t : ℕ}
    (ht : 0 < t) (a : ℕ) :
    (polarAngularNumeratorJet isSin p t a).map
      (fun n => (n : ℚ) / angularDenominator t a) =
        polarAngularJet isSin ((p : ℚ) / t) a := by
  change ((liftUnaryJet (polarAngularCoeff ℤ) _).map (Int.castRingHom ℚ)).map
    (fun x => x / (angularDenominator t a : ℚ)) = _
  rw [liftUnaryJet_map, liftUnaryJet_quotient]
  simp only [polarAngularCoeff_map]
  rw [SecondJet.map_map]
  change liftUnaryJet (polarAngularCoeff ℚ) ((angularNumeratorJet isSin p t a).map
    (fun n : ℤ => (n : ℚ) / angularDenominator t a)) = _
  rw [angularNumeratorJet_div_denominator isSin p ht a]
  rfl

/-- Lifted radial numerator arrays are polynomial-time on signed word inputs. -/
theorem polarRadialNumeratorJet_wordFn (isU : Bool) {W : List Bool → ℕ}
    {P : List Bool → ℤ} {T : List Bool → ℕ} (hp : WordFn W P)
    (ht : WordFn W fun z => (T z : ℤ)) :
    JetWordFn W (fun z => polarRadialNumeratorJet isU (P z) (T z)) := by
  have h := radialNumeratorJet_wordFn isU hp ht
  exact ⟨h.1, fun i => (h.2.1 ()).mul (WordFn.const hp.width (polarRadialCoeff ℤ i)),
    fun i j => ((h.2.2 () ()).mul (WordFn.const hp.width (polarRadialCoeff ℤ i))).mul
      (WordFn.const hp.width (polarRadialCoeff ℤ j))⟩

/-- Lifted angular numerator arrays are polynomial-time at any adequate common word width. -/
theorem polarAngularNumeratorJet_wordFn (isSin : Bool) {A T W : List Bool → ℕ}
    {P : List Bool → ℤ} (hA : UnaryFn A) (hW : UnaryFn W) (hp : WordFn W P)
    (ht : WordFn W fun z => (T z : ℤ))
    (hwidth : ∀ z, arctanWidth (A z + 19) ≤ W z) :
    JetWordFn W (fun z => polarAngularNumeratorJet isSin (P z) (T z) (A z)) := by
  have h := angularNumeratorJet_wordFn isSin hA hW hp ht hwidth
  exact ⟨h.1, fun i => (h.2.1 ()).mul (WordFn.const hW (polarAngularCoeff ℤ i)),
    fun i j => ((h.2.2 () ()).mul (WordFn.const hW (polarAngularCoeff ℤ i))).mul
      (WordFn.const hW (polarAngularCoeff ℤ j))⟩

/-- A common integer denominator for every polar entry derivative component. -/
def polarCommonDenominator (p : ℤ) (t tθ a : ℕ) : ℤ :=
  radialCommonDenominator p t * (angularDenominator tθ (a + 6) : ℤ)

/-- Integer numerators of a guarded radial-phase product through derivative order two. -/
def polarProductNumeratorJet (isSin : Bool) (p : ℤ) (t : ℕ) (pθ : ℤ) (tθ a : ℕ) :
    SecondJet (Fin 2) ℤ :=
  jetMul (polarRadialNumeratorJet true p t) (polarAngularNumeratorJet isSin pθ tθ (a + 6))

/-- The integer product array divided by its common denominator is the rational polar product. -/
theorem polarProductNumeratorJet_div_denominator (isSin : Bool) (p pθ : ℤ) {t tθ : ℕ}
    (ht : 0 < t) (htθ : 0 < tθ) (a : ℕ) :
    (polarProductNumeratorJet isSin p t pθ tθ a).map
      (fun n => (n : ℚ) / (polarCommonDenominator p t tθ a : ℚ)) =
        polarProductJet isSin ((p : ℚ) / t) ((pθ : ℚ) / tθ) a := by
  simp only [polarProductNumeratorJet, polarCommonDenominator, Int.cast_mul, Int.cast_natCast]
  have hmul := jetMul_int_quotient (polarRadialNumeratorJet true p t)
    (polarAngularNumeratorJet isSin pθ tθ (a + 6))
    (radialCommonDenominator p t) (angularDenominator tθ (a + 6))
  simp only [Int.cast_natCast] at hmul
  rw [hmul, polarRadialNumeratorJet_div_denominator true p ht]
  have h := polarAngularNumeratorJet_div_denominator isSin pθ htθ (a + 6)
  simpa only [Int.cast_natCast, polarProductJet] using congrArg
    (fun J => jetMul (polarRadialJet true ((p : ℚ) / t)) J) h

end DyadicEvaluation
