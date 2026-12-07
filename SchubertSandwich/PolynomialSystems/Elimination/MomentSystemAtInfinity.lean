import SchubertSandwich.PolynomialSystems.Elimination.PowerPolynomials
import SchubertSandwich.PolynomialSystems.Elimination.ElementarySupport

/-! # The diagonal specialization of the perturbed stationarity equations -/

namespace PolynomialSystems

open scoped Classical

variable {ι : Type*} [Fintype ι] {n d : ℕ}

private def momentPowerDegree : Option (Fin n) → ℕ
  | none => 0
  | some i => i.val + 1

private theorem momentPowerDegree_injective : Function.Injective (@momentPowerDegree n) := by
  intro x y h
  cases x with
  | none => cases y <;> simp [momentPowerDegree] at h ⊢
  | some x =>
    cases y with
    | none => simp [momentPowerDegree] at h
    | some y =>
      have he : x.val + 1 = y.val + 1 := h
      exact congrArg some (Fin.ext (Nat.add_right_cancel he))

private theorem card_lt_support_of_momentSystem (a : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hA : Function.Injective a) {x : Option (Fin n) → ℂ}
    (hd : 0 < d) (hx : x ≠ 0)
    (hf : ∀ i, x none ^ d + ∑ j : Fin n, (a i : ℂ) ^ (j.val + 1) * x (some j) ^ d = 0) :
    Fintype.card ι < (Finset.univ.filter (fun j => x j ^ d ≠ 0)).card := by
  let c := fun j => x j ^ d
  have hc : c ≠ 0 := by
    intro h
    apply hx
    funext j
    exact (pow_eq_zero_iff hd.ne').mp (congrFun h j)
  apply card_lt_nonzero_of_power_equations a ha hA momentPowerDegree momentPowerDegree_injective c
    hc
  intro i
  rw [Fintype.sum_option]
  simpa only [c, momentPowerDegree, pow_zero, mul_one, one_mul, mul_comm] using hf i

/-- More than `n` active diagonal moment equations have no common nonzero homogeneous
solution in `n + 1` coordinates. -/
theorem eq_zero_of_overdetermined_momentSystem (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (hA : Function.Injective a) (hcard : n < Fintype.card ι) (x : Option (Fin n) → ℂ)
    (hd : 0 < d)
    (hf : ∀ i, x none ^ d + ∑ j : Fin n, (a i : ℂ) ^ (j.val + 1) * x (some j) ^ d = 0) : x = 0 := by
  by_contra hx
  have h := card_lt_support_of_momentSystem a ha hA hd hx hf
  have hb := Finset.card_le_univ (Finset.univ.filter fun j => x j ^ d ≠ 0)
  rw [Fintype.card_option, Fintype.card_fin] at hb
  omega

/-- At infinity the moment equations and the higher elementary symmetric equations
have only the zero solution. -/
theorem eq_zero_at_infinity_of_moment_elementary (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (hA : Function.Injective a) (x : Option (Fin n) → ℂ) (hd : 1 < d) (hinfinity : x none = 0)
    (hf : ∀ i, x none ^ d + ∑ j : Fin n, (a i : ℂ) ^ (j.val + 1) * x (some j) ^ d = 0)
    (he : ∀ ℓ, Fintype.card ι < ℓ → ℓ ≤ n →
      elementaryOfCoordinates (fun j : Fin n => x (some j) ^ (d - 1)) ℓ = 0) : x = 0 := by
  classical
  by_contra hx
  have h := card_lt_support_of_momentSystem a ha hA (Nat.zero_lt_of_lt hd) hx hf
  let A := Finset.univ.filter (fun j : Fin n => x (some j) ^ (d - 1) ≠ 0)
  have hAcard : A.card ≤ Fintype.card ι := card_nonzero_le_of_elementary_zero _ _
    (fun ℓ hl hd' => he ℓ hl (by simpa only [Fintype.card_fin] using hd'))
  have hsub : Finset.univ.filter (fun j => x j ^ d ≠ 0) ⊆ A.image some := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    cases j with
    | none => exact (hj' (by rw [hinfinity, zero_pow (Nat.zero_lt_of_lt hd).ne'])).elim
    | some j =>
      have hp : x (some j) ≠ 0 := fun hz => hj' (by rw [hz, zero_pow (Nat.zero_lt_of_lt hd).ne'])
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, pow_ne_zero _ hp⟩,
        rfl⟩
  exact (not_le_of_gt h) ((Finset.card_le_card hsub).trans (Finset.card_image_le.trans hAcard))

end PolynomialSystems
