import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Bounds.InputRecursionBudget
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Bounds.IntegerRootBounds
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.SquarefreeNormalize
import SchubertSandwich.AlgebraicAlgorithms.Neff.Roots.FactorHeight

/-! # Guard bounds for the integer coordinate projection polynomials -/

namespace PolynomialSystems

open Complex Polynomial
open scoped Polynomial Classical

/-- The distinct-root polynomial used for a real coordinate projection. -/
noncomputable def neffProjectionFactor (p : ℤ[X]) : ℚ[X] :=
  normalizedDeterminantSquarefree (p.map (Int.castRingHom ℚ))

/-- Build all recursion exponents from the integer input shape and requested precision. -/
noncomputable def neffProjectionBudget (p : ℤ[X]) (width precision : ℕ) : NeffRecursionBudget :=
  let degree := (neffProjectionFactor p).natDegree
  let coeffBits := integerMonicFactorCoefficientBits p.natDegree width
  neffInputRecursionBudget degree (width + 1) (integerRootSeparationBits degree coeffBits) precision

private theorem int_rational_real_complex_map (g : ℤ[X]) :
    (((g.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)).map Complex.ofRealHom) =
      g.map (Int.castRingHom ℂ) := by
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1

/-- The monic squarefree projection starts inside the radius and separation envelope. -/
theorem neffProjectionFactor_valid {p : ℤ[X]} (hp : p ≠ 0) (width precision : ℕ)
    (hcoeff : ∀ i, |(p.coeff i : ℝ)| ≤ (2 : ℝ) ^ width) :
    let q := neffProjectionFactor p
    let b := neffProjectionBudget p width precision
    let σ := (1 / 2 : ℝ) ^ integerRootSeparationBits q.natDegree (integerMonicFactorCoefficientBits
      p.natDegree width)
    b.Valid ((2 : ℝ) ^ (width + 1)) σ q := by
  let q := neffProjectionFactor p
  let qR := q.map (Rat.castHom ℝ)
  let Q := qR.map Complex.ofRealHom
  let P := p.map (Int.castRingHom ℂ)
  let b := neffProjectionBudget p width precision
  let coeffBits := integerMonicFactorCoefficientBits p.natDegree width
  let σ := (1 / 2 : ℝ) ^ integerRootSeparationBits q.natDegree coeffBits
  let R := (2 : ℝ) ^ (width + 1)
  let f := Complex.ofRealHom.comp (Rat.castHom ℝ)
  have hq₀ : p.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (show Function.Injective (Int.castRingHom ℚ) from
      Int.cast_injective)).mpr hp
  obtain ⟨hq, hdiv⟩ := monicDetSquarefree_monic_dvd hq₀
  have hQ : Q.Monic := (hq.map (Rat.castHom ℝ)).map Complex.ofRealHom
  have hQmap : q.map f = Q := by dsimp only [Q, qR, f]; rw [Polynomial.map_map]
  have hPmap : (p.map (Int.castRingHom ℚ)).map f = P := by
    change (p.map (Int.castRingHom ℚ)).map (Complex.ofRealHom.comp (Rat.castHom ℝ)) = P
    rw [← Polynomial.map_map]
    exact int_rational_real_complex_map p
  have hsep := monicDetSquarefree_complex_separable f hq₀
  change (q.map f).Separable at hsep
  rw [hQmap] at hsep
  have hRoots (z : ℂ) : Q.IsRoot z ↔ P.IsRoot z := by
    have h := normalizedDeterminantSquarefree_isRoot f hq₀ z
    change (q.map f).IsRoot z ↔ _ at h
    rwa [hQmap, hPmap] at h
  have hRootBound (z : ℂ) (hz : P.IsRoot z) : ‖z‖ ≤ R := integerPolynomial_rootRadius hp hcoeff hz
  obtain ⟨g, hg, hgc⟩ := exists_integralMonicMultiple_bounded p hp hq hdiv le_rfl
    (hcoeff p.natDegree) hRootBound
  change ∀ i, |(g.coeff i : ℝ)| ≤ (2 : ℝ) ^ coeffBits at hgc
  let G := g.map (Int.castRingHom ℂ)
  have hG : G = C (p.leadingCoeff : ℂ) * Q := by
    have he := congrArg (fun p : ℚ[X] => (p.map (Rat.castHom ℝ)).map Complex.ofRealHom) hg
    simp only [Polynomial.map_mul, map_C, Rat.coe_castHom, Rat.cast_intCast] at he
    rwa [int_rational_real_complex_map] at he
  have hlead : (p.leadingCoeff : ℂ) ≠ 0 := by exact_mod_cast leadingCoeff_ne_zero.mpr hp
  have hGn : G ≠ 0 := by rw [hG]; exact mul_ne_zero (C_ne_zero.mpr hlead) hQ.ne_zero
  have hg₀ : g ≠ 0 := fun h => hGn (by simp [G, h])
  have hGdegree : g.natDegree = q.natDegree := by
    calc
      _ = G.natDegree := (natDegree_map_eq_of_injective
          (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective) g).symm
      _ = Q.natDegree := by
        rw [hG, natDegree_mul (C_ne_zero.mpr hlead) hQ.ne_zero, natDegree_C, zero_add]
      _ = _ := (natDegree_map_eq_of_injective (f := Complex.ofRealHom) Complex.ofReal_injective
        qR).trans
        (natDegree_map_eq_of_injective (Rat.castHom ℝ).injective q)
  have hGs : G.Separable := by
    apply (nodup_roots_iff_of_splits hGn (IsAlgClosed.splits G)).mp
    rw [hG, roots_C_mul _ hlead]
    exact nodup_roots hsep
  have hRootG (z : ℂ) (hz : Q.IsRoot z) : G.IsRoot z := by
    change G.eval z = 0
    rw [hG, eval_mul, show Q.eval z = 0 from hz, mul_zero]
  have hsepBound (z w : ℂ) (hz : Q.IsRoot z) (hw : Q.IsRoot w) (hne : z ≠ w) : σ ≤ ‖z - w‖ := by
    have he := integerPolynomial_rootSeparation hg₀ hgc hGs (hRootG z hz) (hRootG w hw) hne
    rwa [hGdegree] at he
  have hqdeg : b.initialDegree = q.natDegree := rfl
  change b.Valid R σ q
  refine ⟨hqdeg.ge, hq, hsep, ?_, ?_⟩
  · intro z hz
    unfold NeffRecursionBudget.nodeRadius
    rw [hqdeg, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    exact hRootBound z ((hRoots z).mp hz)
  · intro z w hz hw hne
    unfold NeffRecursionBudget.nodeSeparation
    rw [hqdeg, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
    exact hsepBound z w hz hw hne

end PolynomialSystems
