import SchubertSandwich.DyadicEvaluation.Rotations.GlobalPolarData
import SchubertSandwich.DyadicEvaluation.Arithmetic.NatJetScalarMaps

/-!
# Integer tables for adjacent embedded polar factors

An adjacent two-by-two block uses its sparse global polar derivative arrays. The complement
has the identity value and zero derivatives. A common denominator clears this whole factor,
and the standard real block representation doubles the matrix dimension.
-/

namespace DyadicEvaluation

open RationalRotations

/-- The local index of either selected adjacent matrix coordinate. -/
def polarLocalIndex (active i : ℕ) : Fin 2 := if i = active then 0 else 1

/-- Sparse integer numerator arrays for one real or imaginary embedded complex entry. -/
def embeddedPolarComplexNumerator (imag : Bool) (active radial angular : ℕ)
    (p : ℤ) (t : ℕ) (pθ : ℤ) (tθ a i j : ℕ) : SecondJet ℕ ℤ :=
  if (i = active ∨ i = active + 1) ∧ (j = active ∨ j = active + 1) then
    globalPolarNumeratorJet imag p t pθ tθ a radial angular
      (polarLocalIndex active i) (polarLocalIndex active j)
  else
    ⟨if imag then 0 else if i = j then polarCommonDenominator p t tθ a else 0,
      fun _ => 0, fun _ _ => 0⟩

/-- Rational derivative arrays for one real or imaginary embedded complex entry. -/
def embeddedPolarComplexJet (imag : Bool) (active radial angular : ℕ)
    (r θ : ℚ) (a i j : ℕ) : SecondJet ℕ ℚ :=
  if (i = active ∨ i = active + 1) ∧ (j = active ∨ j = active + 1) then
    globalPolarJet imag r θ a radial angular
      (polarLocalIndex active i) (polarLocalIndex active j)
  else ⟨if imag then 0 else if i = j then 1 else 0, fun _ => 0, fun _ _ => 0⟩

/-- Integer numerator arrays for one entry of the larger real block matrix. -/
def embeddedPolarRealNumerator (n active radial angular : ℕ)
    (p : ℤ) (t : ℕ) (pθ : ℤ) (tθ a i j : ℕ) : SecondJet ℕ ℤ :=
  if i / n = j / n then
    embeddedPolarComplexNumerator false active radial angular p t pθ tθ a (i % n) (j % n)
  else if i / n = 0 then
    (embeddedPolarComplexNumerator true active radial angular p t pθ tθ a (i % n) (j % n)).map
      Neg.neg
  else embeddedPolarComplexNumerator true active radial angular p t pθ tθ a (i % n) (j % n)

/-- Rational derivative arrays for one entry of the larger real block matrix. -/
def embeddedPolarRealJet (n active radial angular : ℕ) (r θ : ℚ) (a i j : ℕ) :
    SecondJet ℕ ℚ :=
  if i / n = j / n then
    embeddedPolarComplexJet false active radial angular r θ a (i % n) (j % n)
  else if i / n = 0 then
    (embeddedPolarComplexJet true active radial angular r θ a (i % n) (j % n)).map Neg.neg
  else embeddedPolarComplexJet true active radial angular r θ a (i % n) (j % n)

/-- The integer realified matrix factor with every global derivative array. -/
def embeddedPolarNumerator (n active radial angular : ℕ)
    (p : ℤ) (t : ℕ) (pθ : ℤ) (tθ a : ℕ) : NatMatrixJet ℤ :=
  natMatrixJetOfEntries (embeddedPolarRealNumerator n active radial angular p t pθ tθ a)

/-- The rational realified matrix factor with every global derivative array. -/
def embeddedPolarJet (n active radial angular : ℕ) (r θ : ℚ) (a : ℕ) : NatMatrixJet ℚ :=
  natMatrixJetOfEntries (embeddedPolarRealJet n active radial angular r θ a)

/-- The common denominator clears both embedded complex entry arrays and the identity complement. -/
theorem embeddedPolarComplexNumerator_div (imag : Bool) (active radial angular : ℕ)
    (p pθ : ℤ) {t tθ : ℕ} (ht : 0 < t) (htθ : 0 < tθ) (a i j : ℕ) :
    (embeddedPolarComplexNumerator imag active radial angular p t pθ tθ a i j).map
      (fun v : ℤ => (v : ℚ) / (polarCommonDenominator p t tθ a : ℚ)) =
        embeddedPolarComplexJet imag active radial angular ((p : ℚ) / t) ((pθ : ℚ) / tθ) a i j := by
  have hD : (polarCommonDenominator p t tθ a : ℚ) ≠ 0 := by
    exact_mod_cast ne_of_gt (polarCommonDenominator_pos p ht htθ a)
  by_cases hsupport : (i = active ∨ i = active + 1) ∧ (j = active ∨ j = active + 1)
  · simp only [embeddedPolarComplexNumerator, embeddedPolarComplexJet, hsupport]
    exact globalPolarNumeratorJet_div_denominator imag p pθ ht htθ a radial angular _ _
  · simp only [embeddedPolarComplexNumerator, embeddedPolarComplexJet, hsupport, ↓reduceIte]
    apply SecondJet.ext
    · dsimp only [SecondJet.map]
      cases imag <;> by_cases hij : i = j <;>
        simp only [Bool.false_eq_true, ↓reduceIte, hij, Int.cast_zero, zero_div, div_self hD]
    · intro u
      simp only [SecondJet.map, Int.cast_zero, zero_div]
    · intro u v
      simp only [SecondJet.map, Int.cast_zero, zero_div]

/-- The same common denominator clears every entry of the realified factor. -/
theorem embeddedPolarRealNumerator_div (n active radial angular : ℕ)
    (p pθ : ℤ) {t tθ : ℕ} (ht : 0 < t) (htθ : 0 < tθ) (a i j : ℕ) :
    (embeddedPolarRealNumerator n active radial angular p t pθ tθ a i j).map
      (fun v : ℤ => (v : ℚ) / (polarCommonDenominator p t tθ a : ℚ)) =
        embeddedPolarRealJet n active radial angular ((p : ℚ) / t) ((pθ : ℚ) / tθ) a i j := by
  unfold embeddedPolarRealNumerator embeddedPolarRealJet
  split_ifs
  · exact embeddedPolarComplexNumerator_div false active radial angular p pθ ht htθ a _ _
  · have h := embeddedPolarComplexNumerator_div true active radial angular p pθ ht htθ
      a (i % n) (j % n)
    rw [← h]
    ext <;> simp only [SecondJet.map, Int.cast_neg, neg_div]
  · exact embeddedPolarComplexNumerator_div true active radial angular p pθ ht htθ a _ _

/-- One positive common denominator clears the whole realified polar matrix derivative factor. -/
theorem embeddedPolarNumerator_quotient (n active radial angular : ℕ)
    (p pθ : ℤ) {t tθ : ℕ} (ht : 0 < t) (htθ : 0 < tθ) (a : ℕ) :
    natMatrixJetQuotient (embeddedPolarNumerator n active radial angular p t pθ tθ a)
      (polarCommonDenominator p t tθ a) =
        embeddedPolarJet n active radial angular ((p : ℚ) / t) ((pθ : ℚ) / tθ) a := by
  apply SecondJet.ext
  · funext i j
    exact congrArg SecondJet.value
      (embeddedPolarRealNumerator_div n active radial angular p pθ ht htθ a i j)
  · intro u
    funext i j
    exact congrArg (fun J : SecondJet ℕ ℚ => J.first u)
      (embeddedPolarRealNumerator_div n active radial angular p pθ ht htθ a i j)
  · intro u v
    funext i j
    exact congrArg (fun J : SecondJet ℕ ℚ => J.second u v)
      (embeddedPolarRealNumerator_div n active radial angular p pθ ht htθ a i j)

end DyadicEvaluation
