import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.FlattenStationarity
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Polynomial

/-! # The radix stride of the inner deformation and the spatial block -/

namespace PolynomialSystems

variable {n b : ℕ}

private theorem stationarityFlatExponent_entry (s : Fin n →₀ ℕ) (inner : ℕ) (u : Fin b →₀ ℕ)
    (i : Fin n ⊕ Fin (b + 1)) :
    stationarityFlatExponent s inner u (stationarityVariableOrder n b i) =
      Sum.elim s (u.cons inner) i := by
  unfold stationarityFlatExponent
  rw [Finsupp.mapDomain_apply_of_injective (stationarityVariableOrder n b).injective]
  rcases i with j | j
  · exact Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inl ..
  · exact Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inr ..

private theorem radixExponent_sum {n : ℕ} (B : ℕ) (x : Fin n →₀ ℕ) :
    radixExponent B x = ∑ i, x i * B ^ i.val := by
  rw [radixExponent_eq_sum]
  exact Finsupp.sum_fintype x (fun i k => k * B ^ i.val) (fun _ => Nat.zero_mul _)

/-- The inner digit is followed by the spatial index and then the base index. -/
theorem stationarityFlatExponent_address (B inner : ℕ) (s : Fin n →₀ ℕ) (u : Fin b →₀ ℕ) :
    radixExponent B (stationarityFlatExponent s inner u) =
      inner + B * (radixExponent B s + B ^ n * radixExponent B u) := by
  let order := stationarityVariableOrder n b
  let w := stationarityFlatExponent s inner u
  rw [radixExponent_sum, radixExponent_sum, radixExponent_sum]
  have h := Fintype.sum_equiv order
    (fun i => w (order i) * B ^ (order i).val) (fun i => w i * B ^ i.val) (fun _ => rfl)
  change (∑ i, w i * B ^ i.val) = _
  rw [← h, Fintype.sum_sum_type, Fin.sum_univ_succ]
  simp only [order, w, stationarityFlatExponent_entry, Sum.elim_inl, Sum.elim_inr,
    stationarityVariableOrder_inl, stationarityVariableOrder_zero, stationarityVariableOrder_succ,
    Finsupp.cons_zero, Finsupp.cons_succ, pow_zero, Nat.mul_one]
  have hs : (∑ i : Fin n, s i * B ^ (i.val + 1)) = B * ∑ i : Fin n, s i * B ^ i.val := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ac_rfl
  have hu : (∑ i : Fin b, u i * B ^ (n + i.val + 1)) =
      B * B ^ n * ∑ i : Fin b, u i * B ^ i.val := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ, pow_add]
    ac_rfl
  rw [hs, hu]
  ring

/-- Bounded spatial, base, and deformation indices fit the flattened radix box. -/
theorem stationarityFlatExponent_digits {B inner : ℕ} {s : Fin n →₀ ℕ} {u : Fin b →₀ ℕ}
    (hs : ∀ i, s i < B) (hi : inner < B) (hu : ∀ i, u i < B) :
    ∀ j, stationarityFlatExponent s inner u j < B := by
  intro j
  obtain ⟨a, rfl⟩ := (stationarityVariableOrder n b).surjective j
  rw [stationarityFlatExponent_entry]
  rcases a with a | a
  · exact hs a
  · refine Fin.cases ?_ (fun i => ?_) a
    · exact hi
    · exact hu i

/-- The original stationary coefficient is read at one inner-first address. -/
theorem flattenStationarity_radixCoeff {B inner : ℕ} (hB : 1 < B)
    (p : MvPolynomial (Fin n) (Polynomial (MvPolynomial (Fin b) ℤ)))
    (hP : (flattenStationarity n b p).totalDegree < B) (s : Fin n →₀ ℕ) (u : Fin b →₀ ℕ)
    (hs : ∀ i, s i < B) (hi : inner < B) (hu : ∀ i, u i < B) :
    (radixPolynomial B (flattenStationarity n b p)).coeff
      (inner + B * (radixExponent B s + B ^ n * radixExponent B u)) =
        ((p.coeff s).coeff inner).coeff u := by
  rw [← stationarityFlatExponent_address B inner s u,
    coeff_radixPolynomial B hB _ hP _ (stationarityFlatExponent_digits hs hi hu),
    flattenStationarity_coeff]

end PolynomialSystems
