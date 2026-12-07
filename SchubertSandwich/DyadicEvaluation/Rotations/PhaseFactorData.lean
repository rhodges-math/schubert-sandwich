import SchubertSandwich.DyadicEvaluation.Rotations.GlobalAngularData
import SchubertSandwich.DyadicEvaluation.Arithmetic.NatJetBounds
import SchubertSandwich.DyadicEvaluation.Arithmetic.NatJetScalarMaps

/-!
# Common-denominator terminal phase factors

One diagonal complex coordinate carries its sine and cosine phase jets. Every other diagonal
coordinate is the identity. The real block representation gives the same uniform real matrix
factor format as an adjacent polar rotation.
-/

namespace DyadicEvaluation

open RationalRotations

/-- A real or imaginary entry jet of one diagonal phase factor, with integer coefficients. -/
def phaseFactorComplexNumerator (imag : Bool) (active angular : ℕ)
    (p : ℤ) (t a i j : ℕ) : SecondJet ℕ ℤ :=
  if i = j ∧ i = active then globalAngularNumeratorJet imag p t a angular
  else ⟨if imag then 0 else if i = j then (angularDenominator t a : ℤ) else 0,
    fun _ => 0, fun _ _ => 0⟩

/-- A rational real or imaginary entry jet of one diagonal phase factor. -/
def phaseFactorComplexJet (imag : Bool) (active angular : ℕ)
    (θ : ℚ) (a i j : ℕ) : SecondJet ℕ ℚ :=
  if i = j ∧ i = active then globalAngularJet imag θ a angular
  else ⟨if imag then 0 else if i = j then 1 else 0, fun _ => 0, fun _ _ => 0⟩

/-- An integer entry jet of the realified diagonal phase factor. -/
def phaseFactorRealNumerator (n active angular : ℕ) (p : ℤ) (t a i j : ℕ) :
    SecondJet ℕ ℤ :=
  if i / n = j / n then phaseFactorComplexNumerator false active angular p t a (i % n) (j % n)
  else if i / n = 0 then
    (phaseFactorComplexNumerator true active angular p t a (i % n) (j % n)).map Neg.neg
  else phaseFactorComplexNumerator true active angular p t a (i % n) (j % n)

/-- A rational entry jet of the realified diagonal phase factor. -/
def phaseFactorRealJet (n active angular : ℕ) (θ : ℚ) (a i j : ℕ) : SecondJet ℕ ℚ :=
  if i / n = j / n then phaseFactorComplexJet false active angular θ a (i % n) (j % n)
  else if i / n = 0 then
    (phaseFactorComplexJet true active angular θ a (i % n) (j % n)).map Neg.neg
  else phaseFactorComplexJet true active angular θ a (i % n) (j % n)

/-- The complete integer realified diagonal phase factor. -/
def phaseFactorNumerator (n active angular : ℕ) (p : ℤ) (t a : ℕ) : NatMatrixJet ℤ :=
  natMatrixJetOfEntries (phaseFactorRealNumerator n active angular p t a)

/-- The complete rational realified diagonal phase factor. -/
def phaseFactorJet (n active angular : ℕ) (θ : ℚ) (a : ℕ) : NatMatrixJet ℚ :=
  natMatrixJetOfEntries (phaseFactorRealJet n active angular θ a)

/-- One angular denominator clears each complex entry and its identity complement. -/
theorem phaseFactorComplexNumerator_div (imag : Bool) (active angular : ℕ) (p : ℤ)
    {t : ℕ} (ht : 0 < t) (a i j : ℕ) :
    (phaseFactorComplexNumerator imag active angular p t a i j).map
      (fun v : ℤ => (v : ℚ) / angularDenominator t a) =
        phaseFactorComplexJet imag active angular ((p : ℚ) / t) a i j := by
  have hD : (angularDenominator t a : ℚ) ≠ 0 := by
    exact_mod_cast ne_of_gt (angularDenominator_pos ht a)
  by_cases hsupport : i = j ∧ i = active
  · rw [phaseFactorComplexNumerator, phaseFactorComplexJet,
      ite_eq_left hsupport, ite_eq_left hsupport]
    exact globalAngularNumeratorJet_div imag p ht a angular
  · simp only [phaseFactorComplexNumerator, phaseFactorComplexJet, hsupport, ↓reduceIte]
    apply SecondJet.ext
    · dsimp only [SecondJet.map]
      cases imag <;> by_cases hij : i = j <;>
        simp only [Bool.false_eq_true, ↓reduceIte, hij, Int.cast_zero, zero_div,
          Int.cast_natCast, div_self hD]
    · intro u
      simp only [SecondJet.map, Int.cast_zero, zero_div]
    · intro u v
      simp only [SecondJet.map, Int.cast_zero, zero_div]

/-- The same angular denominator clears each realified entry jet. -/
theorem phaseFactorRealNumerator_div (n active angular : ℕ) (p : ℤ)
    {t : ℕ} (ht : 0 < t) (a i j : ℕ) :
    (phaseFactorRealNumerator n active angular p t a i j).map
      (fun v : ℤ => (v : ℚ) / angularDenominator t a) =
        phaseFactorRealJet n active angular ((p : ℚ) / t) a i j := by
  unfold phaseFactorRealNumerator phaseFactorRealJet
  split_ifs
  · exact phaseFactorComplexNumerator_div false active angular p ht a _ _
  · have h := phaseFactorComplexNumerator_div true active angular p ht a (i % n) (j % n)
    rw [← h]
    ext <;> simp only [SecondJet.map, Int.cast_neg, neg_div]
  · exact phaseFactorComplexNumerator_div true active angular p ht a _ _

/-- One positive angular denominator clears the entire realified phase factor jet. -/
theorem phaseFactorNumerator_quotient (n active angular : ℕ) (p : ℤ)
    {t : ℕ} (ht : 0 < t) (a : ℕ) :
    natMatrixJetQuotient (phaseFactorNumerator n active angular p t a)
      (angularDenominator t a) = phaseFactorJet n active angular ((p : ℚ) / t) a := by
  apply SecondJet.ext
  · funext i j
    exact congrArg SecondJet.value (phaseFactorRealNumerator_div n active angular p ht a i j)
  · intro u
    funext i j
    exact congrArg (fun J : SecondJet ℕ ℚ => J.first u)
      (phaseFactorRealNumerator_div n active angular p ht a i j)
  · intro u v
    funext i j
    exact congrArg (fun J : SecondJet ℕ ℚ => J.second u v)
      (phaseFactorRealNumerator_div n active angular p ht a i j)

end DyadicEvaluation
