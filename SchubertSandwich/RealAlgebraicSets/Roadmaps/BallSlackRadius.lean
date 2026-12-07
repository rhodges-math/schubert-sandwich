import SchubertSandwich.RealAlgebraicSets.Roadmaps.WeakPowerPerturbation

/-! # A common ball with slack containing an ordered-field box -/

namespace RealAlgebraicSets

open Finset PolynomialSystems MvPolynomial

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L] {n : ℕ}

/-- A box of a prescribed radius is contained with one unit of
squared-radius slack in a larger ball, also after coefficient extension. -/
theorem exists_ball_radius_with_slack (r : K) (hr : 0 ≤ r) :
    ∃ R > r, 0 < R ∧ ∀ (f : K →+* L), StrictMono f → ∀ x : Fin n → L,
      (∀ i, |x i| ≤ f r) → (∑ i, x i ^ 2) + 1 ≤ f R ^ 2 := by
  let N := (n : K) * r ^ 2
  let R := r + N + 2
  have hN : 0 ≤ N := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg r)
  have hrR : r < R := by dsimp [R]; linarith
  have hR : 0 < R := hr.trans_lt hrR
  have hR₁ : 1 ≤ R := by dsimp [R]; linarith
  have hNR : N + 1 ≤ R := by dsimp [R]; linarith
  have hRsq : R ≤ R ^ 2 := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hR₁ hR.le
  refine ⟨R, hrR, hR, fun f hf x hx => ?_⟩
  have hsum : (∑ i, x i ^ 2) ≤ f N := by
    have h := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin n))) => pow_le_pow_left₀ (abs_nonneg _)
      (hx i) 2)
    simpa only [N, sq_abs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      map_mul, map_natCast, map_pow] using h
  calc
    (∑ i, x i ^ 2) + 1 ≤ f N + 1 := add_le_add_left hsum 1
    _ = f (N + 1) := by rw [map_add, map_one]
    _ ≤ f (R ^ 2) := hf.monotone (hNR.trans hRsq)
    _ = f R ^ 2 := map_pow _ _ _

/-- A squared-radius bound implies every coordinate satisfies the
corresponding box bound. -/
theorem abs_le_of_sqsum_le_radius {R : K} (hR : 0 ≤ R) (x : Fin n → K)
    (hx : (∑ i, x i ^ 2) ≤ R ^ 2) : ∀ i, |x i| ≤ R := by
  intro i
  have hi : x i ^ 2 ≤ ∑ j, x j ^ 2 := single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i)
  have h : |x i| ^ 2 ≤ R ^ 2 := by simpa only [sq_abs] using hi.trans hx
  by_contra! hh
  exact (not_lt_of_ge h) (pow_lt_pow_left₀ hh hR two_ne_zero)

end RealAlgebraicSets
