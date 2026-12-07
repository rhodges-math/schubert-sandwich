import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Fraction.ProductBank
import Mathlib.Data.Fin.Embedding

/-! # Unit-denominator zero padding in a finite rational sum -/

namespace PolynomialSystems.GaussianFraction

open Finset
open scoped BigOperators

/-- A zero entry leaves the shared denominator and both scaled numerator sums unchanged. -/
def padSumInputs {count size : ℕ} (f : Fin count → GaussianFraction) (i : Fin size)
    : GaussianFraction :=
  if h : i.val < count then f ⟨i.val, h⟩ else ofInt 0 0

private theorem eq_of_den_value {a b : GaussianFraction} (hd : a.denominator = b.denominator)
    (h : a.value = b.value) : a = b := by
  cases a with
  | mk u v d hd₁ =>
    cases b with
    | mk u' v' d' hd₂ =>
      dsimp only at hd
      subst d'
      have h₀ : (d : ℚ) ≠ 0 := by exact_mod_cast hd₁.ne'
      have hr := congrArg QuadraticAlgebra.re h
      have hi := congrArg QuadraticAlgebra.im h
      change (u : ℚ) / d = (u' : ℚ) / d at hr
      change (v : ℚ) / d = (v' : ℚ) / d at hi
      rw [div_eq_iff h₀, div_mul_cancel₀ _ h₀] at hr
      rw [div_eq_iff h₀, div_mul_cancel₀ _ h₀] at hi
      have he₁ : u = u' := Int.cast_injective hr
      have he₂ : v = v' := Int.cast_injective hi
      subst u'
      subst v'
      rfl

/-- A rectangular register bank can add zero entries without altering the exact output record. -/
theorem sumBank_padSumInputs {count size : ℕ} (h : count ≤ size) (f : Fin count →
    GaussianFraction) :
    sumBank (padSumInputs (size := size) f) = sumBank f := by
  let e := Fin.castLEEmb h
  let A := (Finset.univ : Finset (Fin count)).map e
  have mem (j : Fin size) : j ∈ A ↔ j.val < count := by
    constructor
    · intro hj
      obtain ⟨i, _, he⟩ := Finset.mem_map.mp hj
      have eq : i.val = j.val := congrArg Fin.val he
      rw [← eq]
      exact i.isLt
    · intro hj
      exact Finset.mem_map.mpr ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have he (i : Fin count) : padSumInputs f (e i) = f i := by
    unfold padSumInputs
    rw [dite_eq_left (show (e i).val < count from i.isLt)]
    exact congrArg f (Fin.ext rfl)
  apply eq_of_den_value
  · change (∏ j : Fin size, (padSumInputs f j).denominator) = ∏ i : Fin count, (f i).denominator
    calc
      _ = ∏ j ∈ A, (padSumInputs f j).denominator := by
        symm
        apply Finset.prod_subset (Finset.subset_univ A)
        intro j _ hj
        rw [padSumInputs, dite_eq_right (fun hn => hj ((mem j).mpr hn))]
        rfl
      _ = _ := by
        rw [Finset.prod_map]
        exact Finset.prod_congr rfl (fun j _ => congrArg GaussianFraction.denominator (he j))
  · rw [value_sumBank, value_sumBank]
    calc
      _ = ∑ j ∈ A, (padSumInputs f j).value := by
        symm
        apply Finset.sum_subset (Finset.subset_univ A)
        intro j _ hj
        rw [padSumInputs, dite_eq_right (fun hn => hj ((mem j).mpr hn))]
        exact (value_ofInt 0 0).trans (by apply QuadraticAlgebra.ext <;> simp)
      _ = _ := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl (fun j _ => congrArg GaussianFraction.value (he j))

end PolynomialSystems.GaussianFraction