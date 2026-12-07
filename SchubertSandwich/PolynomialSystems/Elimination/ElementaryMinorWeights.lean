import SchubertSandwich.PolynomialSystems.Elimination.DiagonalMomentMinor
import SchubertSandwich.PolynomialSystems.Elimination.StationarityPolynomial

/-! # Expressing higher elementary powers through maximal gradient minors -/

namespace PolynomialSystems

open MvPolynomial Matrix
open scoped Classical

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Multiply a minor by the coordinate powers omitted from its chosen columns. -/
noncomputable def weightedGradientMinor {R : Type*} [CommRing R]
    (p : ι → MvPolynomial (Fin n) R) (d : ℕ)
    (A : Finset (Fin n)) (c : ι ↪ Fin n) : MvPolynomial (Fin n) R :=
  (∏ j ∈ A \ (Finset.univ.image c), (X j : MvPolynomial (Fin n) R) ^ (d - 1)) *
    gradientMinor p c

/-- Coefficient specialization commutes with each weighted minor. -/
theorem map_weightedGradientMinor {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (p : ι → MvPolynomial (Fin n) R) (d : ℕ) (A : Finset (Fin n)) (c : ι ↪ Fin n) :
    map g (weightedGradientMinor p d A c) = weightedGradientMinor (fun i => map g (p i)) d A c := by
  rw [weightedGradientMinor, weightedGradientMinor, gradientMinor, gradientMinor, map_mul, map_prod,
    RingHom.map_det]
  simp only [map_pow, map_X]
  congr 1
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, pderiv_map]

/-- A weighted minor has the assigned elementary degree as a degree bound. -/
theorem weightedGradientMinor_totalDegree_le {R : Type*} [CommRing R]
    (p : ι → MvPolynomial (Fin n) R) (d : ℕ)
    (hp : ∀ i, (p i).totalDegree ≤ d) (A : Finset (Fin n)) (c : ι ↪ Fin n)
    (hc : ∀ i, c i ∈ A) : (weightedGradientMinor p d A c).totalDegree ≤ A.card * (d - 1) := by
  classical
  let J := Finset.univ.image c
  have hJ : J ⊆ A := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact hc i
  have hcard : J.card = Fintype.card ι := by
    dsimp only [J]
    rw [Finset.card_image_of_injective _ c.injective, Finset.card_univ]
  have hweight : (∏ j ∈ A \ J, (X j : MvPolynomial (Fin n) R) ^ (d - 1)).totalDegree ≤
      (A.card - J.card) * (d - 1) := by
    apply (totalDegree_finsetProd _ _).trans
    have he : (∑ j ∈ A \ J, ((X j : MvPolynomial (Fin n) R) ^ (d - 1)).totalDegree) ≤
        ∑ _j ∈ A \ J, (d - 1) := by
      apply Finset.sum_le_sum
      intro j _
      exact (isHomogeneous_X_pow (R := R) j (d - 1)).totalDegree_le
    simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.card_sdiff_of_subset hJ] using
      he
  have hminor : (gradientMinor p c).totalDegree ≤ J.card * (d - 1) := by
    rw [hcard, gradientMinor]
    exact totalDegree_det_le _ _ fun i j => (pderiv_totalDegree_lt _ _).trans
      (Nat.sub_le_sub_right (hp i) 1)
  change ((∏ j ∈ A \ J, (X j : MvPolynomial (Fin n) R) ^ (d - 1)) *
    gradientMinor p c).totalDegree ≤ _
  refine (totalDegree_mul _ _).trans ((Nat.add_le_add hweight hminor).trans ?_)
  rw [← Nat.add_mul, Nat.sub_add_cancel (Finset.card_le_card hJ)]

/-- At the diagonal specialization, each weighted minor gives the entire coordinate
power monomial for its set, times a nonzero scalar. -/
theorem weightedGradientMinor_diagonal (d : ℕ) (hd : 0 < d) (a : ι → ℝ)
    (ha : ∀ i, 0 < a i) (haInj : Function.Injective a) (A : Finset (Fin n))
    (c : ι ↪ Fin n) (hc : ∀ i, c i ∈ A) :
    ∃ b : ℂ, b ≠ 0 ∧ weightedGradientMinor (fun i => diagonalMomentConstraint d (a i : ℂ)) d A c =
      C b * ∏ j ∈ A, (X j : MvPolynomial (Fin n) ℂ) ^ (d - 1) := by
  classical
  obtain ⟨b, hb, he⟩ := diagonalMomentGradient_minor d hd a ha haInj c
  let J := Finset.univ.image c
  let t := fun j : Fin n => (X j : MvPolynomial (Fin n) ℂ) ^ (d - 1)
  have hJ : J ⊆ A := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact hc i
  have hprodJ : (∏ j ∈ J, t j) = ∏ i : ι, t (c i) :=
    Finset.prod_image (fun _ _ _ _ h => c.injective h)
  have hprodA : (∏ j ∈ A \ J, t j) * ∏ j ∈ J, t j = ∏ j ∈ A, t j :=
    Finset.prod_sdiff hJ
  refine ⟨b, hb, ?_⟩
  rw [weightedGradientMinor, he]
  change (∏ j ∈ A \ J, t j) * (C b * ∏ i, t (c i)) = C b * ∏ j ∈ A, t j
  rw [← hprodJ, ← hprodA]
  ac_rfl

/-- Each higher elementary power is a linear combination of the weighted maximal
minors at the diagonal specialization. The column choice can be made from the shape. -/
theorem exists_elementaryPower_minor_weights (d : ℕ) (hd : 0 < d) (a : ι → ℝ)
    (ha : ∀ i, 0 < a i) (haInj : Function.Injective a) (ℓ : ℕ)
    (cols : {A // A ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ} → (ι ↪ Fin n))
    (hcols : ∀ A i, cols A i ∈ A.val) :
    ∃ w : {A // A ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ} → ℂ,
      (∀ A, w A ≠ 0) ∧
      elementaryPowerPolynomial (d - 1) ℓ = ∑ A, C (w A) *
        weightedGradientMinor (fun i => diagonalMomentConstraint d (a i : ℂ)) d A.val (cols A) := by
  let D := (Finset.univ : Finset (Fin n)).powersetCard ℓ
  choose b hb hfactor using fun A : {A // A ∈ D} =>
    weightedGradientMinor_diagonal d hd a ha haInj A.val (cols A) (hcols A)
  refine ⟨fun A => (b A)⁻¹, fun A => inv_ne_zero (hb A), ?_⟩
  rw [elementaryPowerPolynomial, ← Finset.sum_coe_sort D]
  apply Finset.sum_congr rfl
  intro A _
  rw [hfactor, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hb A), map_one, one_mul]

end PolynomialSystems
