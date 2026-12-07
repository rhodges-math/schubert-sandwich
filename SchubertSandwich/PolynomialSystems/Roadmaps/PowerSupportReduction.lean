import SchubertSandwich.PolynomialSystems.Roadmaps.GoodRank
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Weight

/-! # Power monomials in the quotient by the leading deformation equations -/
namespace PolynomialSystems

open Finset

private def powerMonomial {A : Type*} [CommMonoid A] {k : ℕ}
    (y : Fin k → A) (e : Fin k →₀ ℕ) : A :=
  e.prod fun j n => y j ^ n

private theorem powerMonomial_add {A : Type*} [CommMonoid A] {k : ℕ}
    (y : Fin k → A) (e e' : Fin k →₀ ℕ) :
    powerMonomial y (e + e') = powerMonomial y e * powerMonomial y e' :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

private theorem powerMonomial_single {A : Type*} [CommMonoid A] {k : ℕ}
    (y : Fin k → A) (j : Fin k) (n : ℕ) : powerMonomial y (Finsupp.single j n) = y j ^ n :=
  Finsupp.prod_single_index (pow_zero _)

private theorem sum_ones {ι : Type*} (s : Finset ι) : (∑ _j ∈ s, (1 : ℕ)) = s.card := by
  simp

private theorem support_card_le_degree {k : ℕ} (e : Fin k →₀ ℕ) :
    e.support.card ≤ e.degree := by
  rw [Finsupp.degree_apply, ← sum_ones]
  exact Finset.sum_le_sum (fun j hj => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj))

private theorem exponent_eq_one_of_support_card {k : ℕ} {e : Fin k →₀ ℕ}
    (he : e.support.card = e.degree) {j : Fin k} (hj : j ∈ e.support) : e j = 1 := by
  have hone : ∀ j ∈ e.support, 1 ≤ e j :=
    fun j hj => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
  by_contra h
  have hs : (∑ _i ∈ e.support, 1) < ∑ i ∈ e.support, e i :=
    Finset.sum_lt_sum hone ⟨j, hj, lt_of_le_of_ne (hone j hj) (Ne.symm h)⟩
  exact (not_lt_of_ge he.ge) (by simpa only [sum_ones, ← Finsupp.degree_apply] using hs)

private theorem exists_repeated_exponent {k : ℕ} {e : Fin k →₀ ℕ}
    (he : e.support.card < e.degree) : ∃ j ∈ e.support, 2 ≤ e j := by
  by_contra! h
  have hs : (∑ j ∈ e.support, e j) ≤ ∑ _j ∈ e.support, (1 : ℕ) :=
    Finset.sum_le_sum (fun j hj => Nat.le_of_lt_succ (h j hj))
  exact (not_le_of_gt he) (by simpa only [sum_ones, ← Finsupp.degree_apply] using hs)

private theorem support_sub_single_of_two_le {k : ℕ} {e : Fin k →₀ ℕ} {i : Fin k}
    (hi : 2 ≤ e i) : (e - Finsupp.single i 1).support = e.support := by
  classical
  ext j
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, Finsupp.tsub_apply]
  by_cases heq : j = i
  · subst j
    rw [Finsupp.single_eq_same]
    omega
  · rw [Finsupp.single_eq_of_ne heq, tsub_zero]

private theorem support_add_single_of_not_mem {k : ℕ} {e : Fin k →₀ ℕ} {i : Fin k}
    (_hi : i ∉ e.support) : (e + Finsupp.single i 1).support = insert i e.support := by
  classical
  ext j
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert]
  by_cases heq : i = j
  · subst j
    simp
  · simp [heq, Ne.symm heq]

/-- Given the squarefree relations from the leading minors, the leading
power equations force these powers of each individual variable to vanish. -/
theorem power_eq_zero_of_goodRank_and_squarefree {K A : Type*} [Field K] [CommRing A]
    [Algebra K A] {m k : ℕ} (B : Matrix (Fin m) (Fin k) K) (hB : HasGoodRank B)
    (y : Fin k → A) (hlinear : ∀ i : Fin m, ∑ j : Fin k, algebraMap K A (B i j) * y j = 0)
    (hsquarefree : ∀ s : Finset (Fin k), s.card = m + 1 → ∏ j ∈ s, y j = 0) :
    ∀ i, y i ^ (m + 1) = 0 := by
  classical
  suffices h : ∀ e : Fin k →₀ ℕ, e.degree = m + 1 → powerMonomial y e = 0 by
    intro i
    simpa only [powerMonomial_single] using h (Finsupp.single i (m + 1)) (by simp)
  have h (deficit : ℕ) : ∀ e : Fin k →₀ ℕ, e.degree = m + 1 →
      m + 1 - e.support.card = deficit → powerMonomial y e = 0 := by
    induction deficit using Nat.strong_induction_on with
    | h deficit ih =>
      intro e he hdef
      have hcard : e.support.card ≤ m + 1 := (support_card_le_degree e).trans_eq he
      by_cases hfull : e.support.card = m + 1
      · calc
          powerMonomial y e = ∏ j ∈ e.support, y j := by
            apply Finset.prod_congr rfl
            intro j hj
            change y j ^ e j = y j
            rw [exponent_eq_one_of_support_card (hfull.trans he.symm) hj, pow_one]
          _ = 0 := hsquarefree _ hfull
      have hsize : e.support.card ≤ m := by omega
      obtain ⟨i, hi, htwo⟩ := exists_repeated_exponent (e := e) (by omega)
      let e' := e - Finsupp.single i 1
      have hsplit : e' + Finsupp.single i 1 = e :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
      have hsupport : e'.support = e.support := support_sub_single_of_two_le htwo
      have hdegree : e'.degree + 1 = m + 1 := by
        simpa only [map_add, Finsupp.degree_single, he] using congrArg Finsupp.degree hsplit
      let v (j : Fin k) := powerMonomial y e' * y j
      have hv (j : Fin k) :
          v j = powerMonomial y (e' + Finsupp.single j 1) := by
        simp only [v, powerMonomial_add, powerMonomial_single, pow_one]
      have hout (j : Fin k) (hj : j ∉ e.support) : v j = 0 := by
        have hj' : j ∉ e'.support := by simpa only [hsupport] using hj
        rw [hv j]
        apply ih (m + 1 - (e' + Finsupp.single j 1).support.card)
        · rw [support_add_single_of_not_mem hj', card_insert_of_notMem hj', hsupport]
          omega
        · simpa only [map_add, Finsupp.degree_single] using hdegree
        · rfl
      have hz : v = 0 := eq_zero_of_goodRank_mulVec B hB e.support hsize v hout (by
        intro i
        calc
          _ = powerMonomial y e' * ∑ j, algebraMap K A (B i j) * y j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun j _ => by dsimp [v]; ring)
          _ = 0 := by rw [hlinear, mul_zero])
      rw [← hsplit, ← hv]
      exact congrFun hz i
  exact fun e he => h (m + 1 - e.support.card) e he rfl

end PolynomialSystems
