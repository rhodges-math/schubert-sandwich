import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.QuotientNormalization

/-! # Integer Cramer numerators for the squarefree multiplicity layers -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

private abbrev ratMap := Int.castRingHom ℚ

/-- The normalized squarefree part only depends on the normalized source polynomial. -/
theorem normalize_neffSquarefreePart_congr {P Q : ℚ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : normalize P = normalize Q) :
    normalize (neffSquarefreePart P) = normalize (neffSquarefreePart Q) := by
  have hderiv : normalize P.derivative = normalize Q.derivative := by
    let u := P.leadingCoeff
    let v := Q.leadingCoeff
    have eP : P.derivative = C u * (normalize P).derivative := by
      rw [← derivative_C_mul, ← polynomial_eq_leadingCoeff_mul_normalize hP]
    have eQ : Q.derivative = C v * (normalize Q).derivative := by
      rw [← derivative_C_mul, ← polynomial_eq_leadingCoeff_mul_normalize hQ]
    rw [eP, eQ, normalize_C_mul_ne_zero (leadingCoeff_ne_zero.mpr hP),
      normalize_C_mul_ne_zero (leadingCoeff_ne_zero.mpr hQ), h]
  let g := normalize (EuclideanDomain.gcd P P.derivative)
  let r := normalize (EuclideanDomain.gcd Q Q.derivative)
  have e : g = r := normalize_gcd_congr h hderiv
  have hg : g ∣ P := (normalize_dvd_iff).mpr (EuclideanDomain.gcd_dvd_left _ _)
  have hr : r ∣ Q := (normalize_dvd_iff).mpr (EuclideanDomain.gcd_dvd_left _ _)
  have hgn : g ≠ 0 := fun h => hP (zero_dvd_iff.mp (h ▸ hg))
  have hrn : r ≠ 0 := fun h => hQ (zero_dvd_iff.mp (h ▸ hr))
  change normalize (P / g) = normalize (Q / r)
  rw [normalize_div_normalize hP hgn hg, normalize_div_normalize hQ hrn hr, h, e]

private theorem integralDerivativeLayer_ratMap {p : ℤ[X]} (hp : p ≠ 0) (k width : ℕ)
    (hcoeff : ∀ j, |(p.coeff j : ℝ)| ≤ (2 : ℝ) ^ width) :
    let F := normalize (derivativePrefixLayer (p.map ratMap) k)
    (integralDerivativeLayer p k).map ratMap = C (p.leadingCoeff : ℚ) * F := by
  intro F
  let P := p.map ratMap
  have hinj : Function.Injective ratMap := Int.cast_injective
  have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hp
  obtain ⟨hmonic, hdiv, _⟩ := derivativePrefixLayer_normalize_spec (Rat.castHom ℂ) hP k
  obtain ⟨g, hg, _⟩ := exists_integralMonicMultiple_bounded p hp hmonic hdiv le_rfl
    (hcoeff p.natDegree) (fun _ h => integerPolynomial_rootRadius hp hcoeff h)
  have he : integralDerivativeLayer p k = g := integralScaledCoefficients_eq hg
  rw [he]
  exact hg

private theorem multiply_leadingCoeff_of_normalized {g N : ℤ[X]} {c : ℤ} {F : ℚ[X]}
    (hN : N ≠ 0) (hG : g.map ratMap = C (c : ℚ) * F)
    (hF : normalize (N.map ratMap) = F) (i : ℕ) :
    N.leadingCoeff * g.coeff i = c * N.coeff i := by
  have inj : Function.Injective ratMap := Int.cast_injective
  have hN' : N.map ratMap ≠ 0 := (Polynomial.map_ne_zero_iff inj).mpr hN
  have en := polynomial_eq_leadingCoeff_mul_normalize hN'
  rw [leadingCoeff_map_of_injective inj, hF] at en
  have hs : (g.coeff i : ℚ) = (c : ℚ) * F.coeff i := by
    have he := congrArg (Polynomial.coeff · i) hG
    rw [coeff_map, coeff_C_mul] at he
    exact he
  have hn : (N.coeff i : ℚ) = (N.leadingCoeff : ℚ) * F.coeff i := by
    have he := congrArg (Polynomial.coeff · i) en
    rw [coeff_map, coeff_C_mul] at he
    exact he
  have Eq : (N.leadingCoeff : ℚ) * g.coeff i = (c : ℚ) * N.coeff i := by
    rw [hs, hn]
    ring
  exact_mod_cast Eq

/-- Recover one coefficient by an exact integer division with the Cramer numerator's leading
coefficient. -/
theorem integralDerivativeLayer_scaledCoeff {p numerator : ℤ[X]} (hp : p ≠ 0)
    (hn : numerator ≠ 0) (k width i : ℕ)
    (hcoeff : ∀ j, |(p.coeff j : ℝ)| ≤ (2 : ℝ) ^ width)
    (hN : normalize (numerator.map ratMap) =
      normalize (derivativePrefixLayer (p.map ratMap) k)) :
    numerator.leadingCoeff * (integralDerivativeLayer p k).coeff i =
      p.leadingCoeff * numerator.coeff i := by
  exact multiply_leadingCoeff_of_normalized
    (g := integralDerivativeLayer p k) (N := numerator) (c := p.leadingCoeff) hn
    (integralDerivativeLayer_ratMap (p := p) hp k width hcoeff) hN i

end PolynomialSystems

namespace RelativizedClasses

open Polynomial PolynomialSystems
open scoped Polynomial

private abbrev ratMap := Int.castRingHom ℚ

/-- The squarefree numerator is obtained by one last derivative GCD and one determinant quotient. -/
noncomputable def integerSquarefreeNumerator (p : ℤ[X]) (size : ℕ) : ℤ[X] :=
  let r := integerGcdPair p p.derivative size
  symbolicSturmQuotient p r p.natDegree r.natDegree

/-- The raw exact quotient represents the same monic squarefree factor. -/
theorem integerSquarefreeNumerator_normalize {p : ℤ[X]} (hp : p ≠ 0) {size : ℕ}
    (hs : p.natDegree + p.derivative.natDegree ≤ size) :
    let N := integerSquarefreeNumerator p size
    N ≠ 0 ∧ normalize (N.map ratMap) = normalize (neffSquarefreePart (p.map ratMap)) := by
  intro N
  let g := integerGcdPair p p.derivative size
  let P := p.map ratMap
  let G := g.map ratMap
  have hf : Function.Injective ratMap := Int.cast_injective
  have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff hf).mpr hp
  have hg : normalize G = normalize (EuclideanDomain.gcd P P.derivative) := by
    have h := integerGcdPair_normalize p p.derivative hs
    rw [← derivative_map] at h
    exact h
  have hdiv : G ∣ P := by
    apply (normalize_dvd_iff).mp
    rw [hg, normalize_dvd_iff]
    exact EuclideanDomain.gcd_dvd_left _ _
  have hgn : G ≠ 0 := fun h => hP (zero_dvd_iff.mp (h ▸ hdiv))
  have hgi : g ≠ 0 := (Polynomial.map_ne_zero_iff hf).mp hgn
  have hd := natDegree_le_of_dvd hdiv hP
  change (g.map ratMap).natDegree ≤ (p.map ratMap).natDegree at hd
  rw [natDegree_map_eq_of_injective hf, natDegree_map_eq_of_injective hf] at hd
  refine ⟨symbolicSturmQuotient_ne_zero_int hp hgi hd, ?_⟩
  exact (symbolicSturmQuotient_normalize_int hp hgi hd).trans (by
    rw [normalize_div_normalize hP hgn hdiv, hg]
    let V := normalize (EuclideanDomain.gcd P P.derivative)
    have hv : V ∣ P := (normalize_dvd_iff).mpr (EuclideanDomain.gcd_dvd_left _ _)
    have hvn : V ≠ 0 := fun h => hP (zero_dvd_iff.mp (h ▸ hv))
    unfold neffSquarefreePart
    rw [normalize_div_normalize hP hvn hv, normalize_idem])


/-- The final raw determinant numerator of the derivative-prefix layer. -/
noncomputable def integerDerivativeLayerNumerator (p : ℤ[X]) (k size : ℕ) : ℤ[X] :=
  integerSquarefreeNumerator (integerDerivativePrefixFactor p k size) size

private theorem integerLayerNumerator_normalize {p : ℤ[X]} (hp : p ≠ 0) {size : ℕ}
    (hsize : p.natDegree + p.natDegree ≤ size) (k : ℕ) :
    let N := integerDerivativeLayerNumerator p k size
    N ≠ 0 ∧
      normalize (N.map ratMap) = normalize (derivativePrefixLayer (p.map ratMap) k) := by
  intro N
  let R := integerDerivativePrefixFactor p k size
  let P := p.map ratMap
  let F := derivativePrefixFactor P k
  have f : Function.Injective ratMap := Int.cast_injective
  have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff f).mpr hp
  have hF : F ≠ 0 := fun h => hP (zero_dvd_iff.mp (h ▸ derivativePrefixFactor_dvd P k))
  have hn : normalize (R.map ratMap) = normalize F :=
    integerDerivativePrefixFactor_normalize hsize k
  have hR : R ≠ 0 := by
    intro e
    rw [e, Polynomial.map_zero, normalize_zero] at hn
    exact (monic_normalize hF).ne_zero hn.symm
  have hQ : R.map ratMap ≠ 0 := (Polynomial.map_ne_zero_iff f).mpr hR
  have hd : R.natDegree ≤ p.natDegree := integerDerivativePrefixFactor_degree_le hsize k
  have hs : R.natDegree + R.derivative.natDegree ≤ size :=
    (Nat.add_le_add hd ((natDegree_derivative_le R).trans ((Nat.sub_le _ _).trans hd))).trans hsize
  obtain ⟨hN, hspec⟩ := integerSquarefreeNumerator_normalize hR hs
  have ha := hspec.trans (normalize_neffSquarefreePart_congr hQ hF hn)
  have hNorm : normalize (N.map ratMap) = normalize (derivativePrefixLayer P k) := by
    rw [derivativePrefixLayer, determinantSquarefreePart_eq hF]
    exact ha
  exact ⟨hN, hNorm⟩

/-- The exact prefix-tree numerator yields each integral multiplicity-layer coefficient. -/
theorem integerDerivativeLayer_reconstruct {p : ℤ[X]} (hp : p ≠ 0) {size : ℕ}
    (hsize : p.natDegree + p.natDegree ≤ size) (k width : ℕ)
    (hc : ∀ j, |(p.coeff j : ℝ)| ≤ (2 : ℝ) ^ width) :
    let N := integerDerivativeLayerNumerator p k size
    N.leadingCoeff ≠ 0 ∧
      ∀ i, N.leadingCoeff * (integralDerivativeLayer p k).coeff i =
        p.leadingCoeff * N.coeff i := by
  intro N
  have h := integerLayerNumerator_normalize (p := p) (size := size) hp hsize k
  have hN : N ≠ 0 := h.1
  have hNorm : normalize (N.map ratMap) = normalize (derivativePrefixLayer (p.map ratMap) k) := h.2
  refine ⟨(leadingCoeff_ne_zero (p := N)).mpr hN, fun i => ?_⟩
  exact integralDerivativeLayer_scaledCoeff (p := p) (numerator := N) hp hN k width i hc hNorm

end RelativizedClasses
