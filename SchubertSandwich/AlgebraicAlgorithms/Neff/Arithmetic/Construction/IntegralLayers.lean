import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.SquarefreeDivisor
import SchubertSandwich.AlgebraicAlgorithms.Neff.Roots.FactorHeight
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Bounds.IntegerRootBounds

/-! # Integral representations of the squarefree multiplicity layers -/

namespace PolynomialSystems

open Complex Polynomial Finset
open scoped Polynomial Classical

/-- Scale a rational polynomial through a shared denominator by reading
the integer value of each scaled coefficient. -/
noncomputable def integralScaledCoefficients (q : ℚ[X]) (denominator : ℤ) : ℤ[X] :=
  ∑ i ∈ range (q.natDegree + 1), monomial i ⌊(denominator : ℚ) * q.coeff i⌋

private theorem integralScaledCoefficients_coeff (q : ℚ[X]) (denominator : ℤ) (i : ℕ) :
    (integralScaledCoefficients q denominator).coeff i = ⌊(denominator : ℚ) * q.coeff i⌋ := by
  unfold integralScaledCoefficients
  rw [finsetSum_coeff]
  by_cases hi : i ≤ q.natDegree
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      exact coeff_monomial_of_ne _ hj.symm
    · exact fun h => False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi), mul_zero, Int.floor_zero]
    apply Finset.sum_eq_zero
    intro j hj
    exact coeff_monomial_of_ne _ (by have h := Finset.mem_range.mp hj; omega)

/-- Floor recovery reproduces any integral polynomial with the certified
scaled rational coefficients. -/
theorem integralScaledCoefficients_eq {q : ℚ[X]} {denominator : ℤ} {g : ℤ[X]}
    (hg : g.map (Int.castRingHom ℚ) = C (denominator : ℚ) * q) :
    integralScaledCoefficients q denominator = g := by
  ext i
  rw [integralScaledCoefficients_coeff]
  have h := congrArg (fun p : ℚ[X] => p.coeff i) hg
  simp only [coeff_map, coeff_C_mul, Int.coe_castRingHom] at h
  rw [← h, Int.floor_intCast]

/-- Use the initial leading coefficient as the shared denominator of the kth
normalized squarefree factor. -/
noncomputable def integralDerivativeLayer (p : ℤ[X]) (k : ℕ) : ℤ[X] :=
  integralScaledCoefficients (normalize (derivativePrefixLayer (p.map (Int.castRingHom ℚ)) k))
    p.leadingCoeff

/-- The exact coefficient representation has the stated uniform bound and
recovers precisely the kth layer, up to the common nonzero leading scalar. -/
theorem integralDerivativeLayer_spec {p : ℤ[X]} (hp : p ≠ 0) (k width : ℕ)
    (hcoeff : ∀ i, |(p.coeff i : ℝ)| ≤ (2 : ℝ) ^ width) :
    let q := normalize (derivativePrefixLayer (p.map (Int.castRingHom ℚ)) k)
    let g := integralDerivativeLayer p k
    g ≠ 0 ∧ g.map (Int.castRingHom ℂ) = C (p.leadingCoeff : ℂ) * q.map (Rat.castHom ℂ) ∧
      ∀ i, |(g.coeff i : ℝ)| ≤ (2 : ℝ) ^ integerMonicFactorCoefficientBits p.natDegree width := by
  let P := p.map (Int.castRingHom ℚ)
  let q := normalize (derivativePrefixLayer P k)
  let f := Rat.castHom ℂ
  have hP : P ≠ 0 :=
    (Polynomial.map_ne_zero_iff (show Function.Injective (Int.castRingHom ℚ) from
      Int.cast_injective)).mpr hp
  obtain ⟨hmonic, hdiv, _⟩ := derivativePrefixLayer_normalize_spec f hP k
  obtain ⟨g, hg, hbound⟩ := exists_integralMonicMultiple_bounded p hp hmonic hdiv le_rfl
    (hcoeff p.natDegree) (fun _ h => integerPolynomial_rootRadius hp hcoeff h)
  have hg' := integralScaledCoefficients_eq hg
  have h := congrArg (Polynomial.map f) hg
  simp only [Polynomial.map_mul, map_C, Polynomial.map_map, f, Rat.coe_castHom,
    Rat.cast_intCast] at h
  have hmap : g.map (Int.castRingHom ℂ) = C (p.leadingCoeff : ℂ) * q.map f := by
    exact h
  have hlead : (p.leadingCoeff : ℂ) ≠ 0 := by exact_mod_cast leadingCoeff_ne_zero.mpr hp
  have hgnz : g ≠ 0 := fun h0 => by
    rw [h0, Polynomial.map_zero] at hmap
    exact (mul_ne_zero (C_ne_zero.mpr hlead) (hmonic.map f).ne_zero) hmap.symm
  change integralDerivativeLayer p k ≠ 0 ∧
    (integralDerivativeLayer p k).map (Int.castRingHom ℂ) = _ ∧ _
  change integralDerivativeLayer p k = g at hg'
  rw [hg']
  exact ⟨hgnz, hmap, hbound⟩

/-- The kth encoded factor is squarefree and has exactly the corresponding
layer's multiset of complex roots. -/
theorem integralDerivativeLayer_roots {p : ℤ[X]} (hp : p ≠ 0) {k : ℕ}
    (hk : 0 < k) (hkd : k ≤ p.natDegree) (width : ℕ)
    (hcoeff : ∀ i, |(p.coeff i : ℝ)| ≤ (2 : ℝ) ^ width) :
    let g := (integralDerivativeLayer p k).map (Int.castRingHom ℂ)
    let P := p.map (Int.castRingHom ℚ)
    g.Separable ∧ g.roots = ((derivativePrefixLayer P k).map (Rat.castHom ℂ)).roots := by
  let g := (integralDerivativeLayer p k).map (Int.castRingHom ℂ)
  let P := p.map (Int.castRingHom ℚ)
  let f := Rat.castHom ℂ
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hp
  have hPdeg : P.natDegree = p.natDegree := natDegree_map_eq_of_injective hinj p
  obtain ⟨hgnz, hf, _⟩ := integralDerivativeLayer_spec hp k width hcoeff
  have hlead : (p.leadingCoeff : ℂ) ≠ 0 := by exact_mod_cast leadingCoeff_ne_zero.mpr hp
  have hRoots : g.roots = ((derivativePrefixLayer P k).map f).roots := by
    change ((integralDerivativeLayer p k).map (Int.castRingHom ℂ)).roots = _
    rw [hf, roots_C_mul _ hlead, Polynomial.map_normalize, roots_normalize]
  refine ⟨?_, hRoots⟩
  have hgnz' : g ≠ 0 := (Polynomial.map_ne_zero_iff
    (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective)).mpr hgnz
  apply (nodup_roots_iff_of_splits hgnz' (IsAlgClosed.splits g)).mp
  rw [hRoots, Multiset.nodup_iff_count_le_one]
  intro z
  rw [count_roots, derivativeLayer_rootMultiplicity_map f hP hk (hPdeg.symm ▸ hkd)]
  split_ifs <;> omega

end PolynomialSystems
