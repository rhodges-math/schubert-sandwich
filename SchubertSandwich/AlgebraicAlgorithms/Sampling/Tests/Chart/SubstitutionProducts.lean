import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.Chart.SubstitutionEval
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Flat.UnivariateChart

/-! # Meaning of each padded homogeneous chart product -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial
open scoped Polynomial BigOperators

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private theorem chartCoordinatePower_zero (n base degree t : ℕ) :
    chartCoordinatePower n base degree t 0 =
      degree - (exponentAtAddress (n := n) base t).degree := by
  rw [chartCoordinatePower, ite_eq_left rfl, Finsupp.degree_eq_sum]
  rfl

private theorem chartCoordinatePower_succ {n : ℕ} (base degree t : ℕ) (i : Fin n) :
    chartCoordinatePower n base degree t i.succ.val = exponentAtAddress base t i := by
  rw [chartCoordinatePower, Fin.val_succ, ite_eq_right (Nat.succ_ne_zero _),
    Nat.add_sub_cancel, min_eq_right i.isLt.le]
  rfl

/-- The factors in one active monomial give its coefficient and the
homogeneous powers of each coordinate. -/
theorem chartSubstitutionProduct_active {q n base degree size : ℕ}
    (hsize : (n + 1) * (degree + 1) + 1 ≤ size)
    (coefficients : ℕ → ℕ → (Word q)[X]) (coordinate : ℕ → (Word q)[X])
    (row : ℕ) (t : Fin (base ^ n)) (hDegree : exponentAddressDegree n base t.val ≤ degree) :
    let e := exponentAtAddress (n := n) base t.val
    (∏ k ∈ Finset.range size, chartSubstitutionFactor n base degree coefficients coordinate
      row t.val k) =
      coefficients row t.val * (∏ i : Fin n, coordinate i.succ.val ^ e i) *
        coordinate 0 ^ (degree - e.degree) := by
  intro e
  let f := chartSubstitutionFactor n base degree coefficients coordinate row t.val
  have hf : f 0 = coefficients row t.val := by
    simp only [f, chartSubstitutionFactor, ite_true, ite_eq_left (And.intro t.isLt hDegree)]
  have hs : 0 < size := by omega
  obtain ⟨size, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  change (∏ k ∈ Finset.range (size + 1), f k) = _
  rw [Finset.prod_range_succ', hf]
  have hFit : (n + 1) * (degree + 1) ≤ size := by omega
  have hTerm (i : ℕ) (hi : i < n + 1) : chartCoordinatePower n base degree t.val i
    ≤ degree + 1 := by
    let pred (j : Fin (n + 1)) := chartCoordinatePower n base degree t.val j.val ≤ degree + 1
    change pred ⟨i, hi⟩
    refine Fin.cases (motive := pred) ?_ (fun j => ?_) ⟨i, hi⟩
    all_goals dsimp only [pred]
    · rw [Fin.val_zero, chartCoordinatePower_zero]
      exact (Nat.sub_le _ _).trans (Nat.le_succ _)
    · rw [chartCoordinatePower_succ]
      exact (truncatedExponent_coordinate_le (truncatedExponentAtAddress t.val hDegree) j).trans
        (Nat.le_succ _)
  have hTail (j : ℕ) : f (j + 1) =
      rectangularPowerFactor (n + 1) (degree + 1) coordinate (chartCoordinatePower n base degree
        t.val) j := by
    simp only [f, chartSubstitutionFactor, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  simp_rw [hTail]
  rw [rectangularPowerFactor_prod hFit coordinate _ hTerm, Fin.prod_univ_succ]
  simp only [Fin.val_zero, chartCoordinatePower_zero, chartCoordinatePower_succ, e]
  ac_rfl

/-- Every unrepresented monomial makes a zero contribution to the sum. -/
theorem chartSubstitutionProduct_inactive {q n base degree size t : ℕ} (hs : 0 < size)
    (coefficients : ℕ → ℕ → (Word q)[X]) (coordinate : ℕ → (Word q)[X]) (row : ℕ)
    (h : ¬(t < base ^ n ∧ exponentAddressDegree n base t ≤ degree)) :
    (∏ k ∈ Finset.range size, chartSubstitutionFactor n base degree coefficients coordinate
      row t k) = 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  have h0 : chartSubstitutionFactor n base degree coefficients coordinate row t 0 = 0 := by
    simp only [chartSubstitutionFactor, ite_true, ite_eq_right h]
  rw [Finset.prod_range_succ', h0, mul_zero]

end RelativizedClasses
