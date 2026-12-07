import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import SchubertSandwich.PolynomialSystems.Elimination.SturmChain

/-! # Removing repeated roots and zero tests from signed queries -/
namespace PolynomialSystems

open Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- The quotient by the gcd with the derivative keeps every root once. -/
noncomputable def squarefreeQueryPolynomial (p : Polynomial K) : Polynomial K :=
  p / EuclideanDomain.gcd p p.derivative

private theorem gcd_derivative_ne_zero {p : Polynomial K} (hp : p ≠ 0) :
    EuclideanDomain.gcd p p.derivative ≠ 0 := by
  intro he
  exact hp (zero_dvd_iff.mp (he ▸ EuclideanDomain.gcd_dvd_left p p.derivative))

private theorem gcd_mul_squarefreeQueryPolynomial {p : Polynomial K} (hp : p ≠ 0) :
    EuclideanDomain.gcd p p.derivative * squarefreeQueryPolynomial p = p :=
  EuclideanDomain.mul_div_cancel' (gcd_derivative_ne_zero hp) (EuclideanDomain.gcd_dvd_left _ _)

private theorem squarefreeQueryPolynomial_dvd {p : Polynomial K} (hp : p ≠ 0) :
    squarefreeQueryPolynomial p ∣ p :=
  ⟨_, (gcd_mul_squarefreeQueryPolynomial hp).symm.trans (mul_comm _ _)⟩

/-- The squarefree part of a nonzero polynomial is nonzero. -/
theorem squarefreeQueryPolynomial_ne_zero {p : Polynomial K} (hp : p ≠ 0) :
    squarefreeQueryPolynomial p ≠ 0 := by
  intro hz
  exact hp ((gcd_mul_squarefreeQueryPolynomial hp).symm.trans (by rw [hz, mul_zero]))

/-- The exact multiplicity after the common derivative factors have been removed. -/
theorem rootMultiplicity_squarefreeQuery [CharZero K] {p : Polynomial K}
    (hp : p ≠ 0) (x : K) :
    (squarefreeQueryPolynomial p).rootMultiplicity x = if p.IsRoot x then 1 else 0 := by
  by_cases hx : p.IsRoot x
  · rw [ite_eq_left hx]
    let d := EuclideanDomain.gcd p p.derivative
    have hd : d ≠ 0 := gcd_derivative_ne_zero hp
    have hder : p.derivative ≠ 0 := by
      intro h
      have heq := eq_C_of_derivative_eq_zero h
      rw [heq, IsRoot, eval_C] at hx
      exact hp (by rw [heq, hx, C_0])
    have hupper : d.rootMultiplicity x ≤ p.rootMultiplicity x - 1 := by
      rw [← derivative_rootMultiplicity_of_root hx]
      exact rootMultiplicity_le_rootMultiplicity_of_dvd hder (EuclideanDomain.gcd_dvd_right _ _) x
    have hlower : p.rootMultiplicity x - 1 ≤ d.rootMultiplicity x := by
      apply (le_rootMultiplicity_iff hd).mpr
      apply EuclideanDomain.dvd_gcd
      · exact (pow_dvd_pow _ (Nat.sub_le _ _)).trans (pow_rootMultiplicity_dvd p x)
      · rw [← derivative_rootMultiplicity_of_root hx]
        exact pow_rootMultiplicity_dvd _ _
    have he := gcd_mul_squarefreeQueryPolynomial hp
    change d * squarefreeQueryPolynomial p = p at he
    have hpm : 0 < p.rootMultiplicity x := (rootMultiplicity_pos hp).mpr hx
    have hsum : p.rootMultiplicity x = d.rootMultiplicity x +
        (squarefreeQueryPolynomial p).rootMultiplicity x := by
      conv_lhs => rw [← he]
      exact rootMultiplicity_mul (he.symm ▸ hp)
    omega
  · rw [ite_eq_right hx]
    have h := rootMultiplicity_le_rootMultiplicity_of_dvd hp
      (squarefreeQueryPolynomial_dvd hp) x
    rw [rootMultiplicity_eq_zero hx] at h
    exact Nat.eq_zero_of_le_zero h

/-- Passing to the squarefree part preserves the roots in characteristic zero. -/
theorem isRoot_squarefreeQueryPolynomial_iff [CharZero K] {p : Polynomial K} (hp : p ≠ 0) (x : K) :
    (squarefreeQueryPolynomial p).IsRoot x ↔ p.IsRoot x := by
  rw [← rootMultiplicity_pos (squarefreeQueryPolynomial_ne_zero hp),
    rootMultiplicity_squarefreeQuery hp]
  by_cases h : p.IsRoot x
  · simp only [ite_eq_left h, Nat.zero_lt_one, true_iff]
    exact h
  · simp only [ite_eq_right h, Nat.lt_irrefl, false_iff]
    exact h

/-- The squarefree quotient is separable, as is seen over an algebraic closure. -/
theorem separable_squarefreeQueryPolynomial [CharZero K] {p : Polynomial K} (hp : p ≠ 0) :
    (squarefreeQueryPolynomial p).Separable := by
  classical
  let f := algebraMap K (AlgebraicClosure K)
  have hf : (p.map f) ≠ 0 := map_ne_zero hp
  have hmap : (squarefreeQueryPolynomial p).map f = squarefreeQueryPolynomial (p.map f) := by
    rw [squarefreeQueryPolynomial, squarefreeQueryPolynomial, Polynomial.map_div, ← gcd_map,
      derivative_map]
  rw [← separable_map f, hmap, ← nodup_roots_iff_of_splits (squarefreeQueryPolynomial_ne_zero hf)
    (IsAlgClosed.splits _), Multiset.nodup_iff_count_le_one]
  intro x
  rw [count_roots, rootMultiplicity_squarefreeQuery hf]
  split_ifs <;> omega

/-- Quotient of a polynomial by its common factors with a test. -/
noncomputable def nonzeroTestPolynomial (p g : Polynomial K) : Polynomial K :=
  p / EuclideanDomain.gcd p g

private theorem gcd_mul_nonzeroTestPolynomial {p : Polynomial K} (hp : p ≠ 0)
    (g : Polynomial K) : EuclideanDomain.gcd p g * nonzeroTestPolynomial p g = p := by
  apply EuclideanDomain.mul_div_cancel'
  · intro he
    exact hp (zero_dvd_iff.mp (he ▸ EuclideanDomain.gcd_dvd_left p g))
  · exact EuclideanDomain.gcd_dvd_left _ _

/-- Removing common factors from a separable polynomial leaves a separable
polynomial coprime to the test. Its roots are precisely the remaining roots. -/
theorem nonzeroTestPolynomial_spec {p g : Polynomial K} (hp : p.Separable) :
    (nonzeroTestPolynomial p g).Separable ∧ IsCoprime (nonzeroTestPolynomial p g) g ∧
      ∀ x, (nonzeroTestPolynomial p g).IsRoot x ↔ p.IsRoot x ∧ ¬g.IsRoot x := by
  let r := nonzeroTestPolynomial p g
  let d := EuclideanDomain.gcd p g
  have hmul : d * r = p := gcd_mul_nonzeroTestPolynomial hp.ne_zero g
  have hsep : (d * r).Separable := hmul.symm ▸ hp
  have hcop := hsep.isCoprime
  have hrd : r ∣ p := ⟨d, hmul.symm.trans (mul_comm _ _)⟩
  refine ⟨hsep.of_mul_right, ?_, fun x => ?_⟩
  · apply isRelPrime_iff_isCoprime.mp
    intro q hqr hqg
    exact hcop.isUnit_of_dvd' (EuclideanDomain.dvd_gcd (hqr.trans hrd) hqg) hqr
  · constructor
    · intro hr
      have hpr : p.IsRoot x := by rw [← hmul, IsRoot, eval_mul, hr.eq_zero, mul_zero]
      refine ⟨hpr, fun hg => ?_⟩
      have hd : d.IsRoot x := isRoot_gcd_iff_isRoot_left_right.mpr ⟨hpr, hg⟩
      exact (coprime_eval_disjoint hcop x).elim (fun h => h hd) (fun h => h hr)
    · rintro ⟨hp, hg⟩
      have hd : ¬d.IsRoot x := fun h => hg (isRoot_gcd_iff_isRoot_left_right.mp h).2
      rw [← hmul, IsRoot, eval_mul] at hp
      exact (mul_eq_zero.mp hp).resolve_left hd

end PolynomialSystems
