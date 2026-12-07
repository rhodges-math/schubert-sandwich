
import SchubertSandwich.AlgebraicAlgorithms.Neff.Roots.RootResultant
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.PaddedResultant

/-! # Separation of distinct roots of a square-free integer polynomial -/

namespace PolynomialSystems

open Complex Polynomial Finset
open scoped Polynomial BigOperators

private theorem prod_rootDistance_le {ι : Type*} [Fintype ι] {roots : ι → ℂ}
    (R D : ℝ) (hD : 1 ≤ D) (hRD : 2 * R ≤ D) (hroots : ∀ i, ‖roots i‖ ≤ R)
    (i : ι) (s : Finset ι) :
    (∏ j ∈ s, ‖roots i - roots j‖) ≤ D ^ Fintype.card ι := by
  have hbound (j : ι) : ‖roots i - roots j‖ ≤ D := by
    refine (norm_sub_le _ _).trans ?_
    linarith [hroots i, hroots j]
  calc
    _ ≤ ∏ _ ∈ s, D := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hbound j)
    _ = D ^ s.card := by rw [Finset.prod_const]
    _ ≤ _ := pow_le_pow_right₀ hD (Finset.card_le_univ s)

private theorem norm_derivative_at_root_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℂ[X]} {roots : ι → ℂ} {lead : ℂ}
    (hq : q = C lead * ∏ i, (X - C (roots i)))
    (R L D : ℝ) (hlead : ‖lead‖ ≤ L) (hD : 1 ≤ D) (hRD : 2 * R ≤ D)
    (hroots : ∀ i, ‖roots i‖ ≤ R) (i : ι) :
    ‖q.derivative.eval (roots i)‖ ≤ L * D ^ Fintype.card ι := by
  rw [derivative_eval_eq_prod_differences roots lead hq i, norm_mul, norm_prod]
  exact mul_le_mul hlead (prod_rootDistance_le R D hD hRD hroots i _)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans hlead)

private theorem norm_derivative_at_root_le_with_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℂ[X]} {roots : ι → ℂ} {lead : ℂ}
    (hq : q = C lead * ∏ i, (X - C (roots i)))
    (R L D : ℝ) (hlead : ‖lead‖ ≤ L) (hD : 1 ≤ D) (hRD : 2 * R ≤ D)
    (hroots : ∀ i, ‖roots i‖ ≤ R) (i j : ι) (hij : i ≠ j) :
    ‖q.derivative.eval (roots i)‖ ≤ (L * D ^ Fintype.card ι) * ‖roots i - roots j‖ := by
  have hmem : j ∈ (univ : Finset ι).erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  rw [derivative_eval_eq_prod_differences roots lead hq i, norm_mul, norm_prod,
    ← Finset.mul_prod_erase _ _ hmem]
  rw [mul_left_comm ‖lead‖, mul_comm (L * D ^ Fintype.card ι)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact mul_le_mul hlead (prod_rootDistance_le R D hD hRD hroots i _)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans hlead)

private theorem norm_resultant_derivative_le_with_pair {ι : Type*} [Fintype ι]
    [DecidableEq ι] {q : ℂ[X]} {roots : ι → ℂ} {lead : ℂ}
    (hdeg : q.natDegree = Fintype.card ι) (hq : q = C lead * ∏ i, (X - C (roots i)))
    (R L D : ℝ) (hlead : ‖lead‖ ≤ L) (hL : 1 ≤ L) (hD : 1 ≤ D) (hRD : 2 * R ≤ D)
    (hroots : ∀ i, ‖roots i‖ ≤ R) (i j : ι) (hij : i ≠ j) :
    ‖q.resultant q.derivative (Fintype.card ι) (Fintype.card ι)‖ ≤
      (L ^ Fintype.card ι * (L * D ^ Fintype.card ι) ^ Fintype.card ι) * ‖roots i - roots j‖ := by
  let n := Fintype.card ι
  let H := L * D ^ n
  have hH : 1 ≤ H := by
    dsimp [H]
    exact one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ hD)
  have hrest : (∏ a ∈ (univ : Finset ι).erase i, ‖q.derivative.eval (roots a)‖) ≤ H ^ (n - 1) := by
    calc
      _ ≤ ∏ _ ∈ (univ : Finset ι).erase i, H :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun a _ =>
          norm_derivative_at_root_le hq R L D hlead hD hRD hroots a)
      _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ]
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨i⟩
  have hDer : q.derivative.natDegree ≤ n :=
    (natDegree_derivative_le q).trans ((Nat.sub_le _ _).trans_eq hdeg)
  rw [resultant_eq_lead_pow_prod_eval q.derivative roots lead _ hDer hq, norm_mul, norm_pow,
    norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  change _ ≤ (L ^ n * H ^ n) * ‖roots i - roots j‖
  calc
    _ ≤ L ^ n * ((H * ‖roots i - roots j‖) * H ^ (n - 1)) := by
      apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hlead n) _
        (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
        (pow_nonneg (zero_le_one.trans hL) _)
      exact mul_le_mul (norm_derivative_at_root_le_with_pair hq R L D hlead hD hRD hroots i j hij)
        hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (mul_nonneg (zero_le_one.trans hH) (norm_nonneg _))
    _ = _ := by
      have heq : H * H ^ (n - 1) = H ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
      rw [show (H * ‖roots i - roots j‖) * H ^ (n - 1) =
        (H * H ^ (n - 1)) * ‖roots i - roots j‖ by ring, heq, mul_assoc]

private theorem one_le_norm_integer {z : ℤ} (hz : z ≠ 0) : 1 ≤ ‖(z : ℂ)‖ := by
  rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs]
  have habs : 1 ≤ z.natAbs := Nat.one_le_iff_ne_zero.mpr (by simpa using hz)
  exact_mod_cast habs

private theorem one_le_norm_integerDerivResultant {p : ℤ[X]} {n : ℕ}
    (hn : 0 < n) (hdeg : (p.map (Int.castRingHom ℂ)).natDegree = n)
    (hsep : (p.map (Int.castRingHom ℂ)).Separable) :
    let q := p.map (Int.castRingHom ℂ)
    1 ≤ ‖q.resultant q.derivative n n‖ := by
  let q := p.map (Int.castRingHom ℂ)
  change 1 ≤ ‖q.resultant q.derivative n n‖
  have hdq : q.natDegree = n := hdeg
  have hder : q.derivative.natDegree ≤ n :=
    (natDegree_derivative_le q).trans ((Nat.sub_le _ _).trans_eq hdq)
  have hc : IsCoprime q q.derivative := hsep
  have hres0 : q.resultant q.derivative n n ≠ 0 :=
    (paddedResultant_eq_zero_iff_commonRoot hn hdq.le hder (Or.inl hdq)).not.mpr
      (isCoprime_iff_no_common_complex_root _ _ |>.mp hc)
  have hmap : q.resultant q.derivative n n = (p.resultant p.derivative n n : ℂ) := by
    dsimp only [q]
    rw [derivative_map, resultant_map_map]
    rfl
  rw [hmap] at hres0 ⊢
  exact one_le_norm_integer (by exact_mod_cast hres0)

/-- A nonzero integer resultant gives an explicit separation bound between
different roots of a square-free integer polynomial. -/
theorem integerPolynomial_rootDistance_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℤ[X]) (roots : ι → ℂ) (lead : ℂ)
    (hdeg : (p.map (Int.castRingHom ℂ)).natDegree = Fintype.card ι)
    (hfac : p.map (Int.castRingHom ℂ) = C lead * ∏ i, (X - C (roots i)))
    (hsep : (p.map (Int.castRingHom ℂ)).Separable)
    (R L D : ℝ) (hlead : ‖lead‖ ≤ L) (hL : 1 ≤ L) (hD : 1 ≤ D) (hRD : 2 * R ≤ D)
    (hroots : ∀ i, ‖roots i‖ ≤ R) (i j : ι) (hij : i ≠ j) :
    1 / (L ^ Fintype.card ι * (L * D ^ Fintype.card ι) ^ Fintype.card ι) ≤ ‖roots i - roots j‖ := by
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hlo := one_le_norm_integerDerivResultant hn hdeg hsep
  have hhi := norm_resultant_derivative_le_with_pair hdeg hfac R L D hlead hL hD hRD hroots i j hij
  have hLp := zero_lt_one.trans_le hL
  have hDp := zero_lt_one.trans_le hD
  exact (div_le_iff₀ (by positivity)).mpr (by
    simpa only [mul_comm _ ‖roots i - roots j‖] using hlo.trans hhi)

end PolynomialSystems
