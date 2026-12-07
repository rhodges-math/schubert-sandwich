import SchubertSandwich.PolynomialSystems.Elimination.RawGradientResultant
import Mathlib.Algebra.MvPolynomial.CommRing

/-! # Degree bounds in each of two coefficient parameters -/

namespace PolynomialSystems

open Polynomial

variable {K : Type*} [CommRing K]

/-- The two parameters have separate uniform degree caps. -/
def ParameterDegreesLE (p : Polynomial (Polynomial K)) (a b : ℕ) : Prop :=
  p.natDegree ≤ a ∧ ∀ j, (p.coeff j).natDegree ≤ b

namespace ParameterDegreesLE

variable {p q : Polynomial (Polynomial K)} {a b c d : ℕ}

/-- Both parameter bounds can be weakened independently. -/
theorem mono (hp : ParameterDegreesLE p a b) (ha : a ≤ c) (hb : b ≤ d) :
    ParameterDegreesLE p c d :=
  ⟨hp.1.trans ha, fun j => (hp.2 j).trans hb⟩

/-- The zero polynomial satisfies any pair of parameter bounds. -/
theorem zero (a b : ℕ) : ParameterDegreesLE (0 : Polynomial (Polynomial K)) a b := by
  simp [ParameterDegreesLE]

/-- The unit is constant in both parameters. -/
theorem one : ParameterDegreesLE (1 : Polynomial (Polynomial K)) 0 0 := by
  refine ⟨natDegree_one.le, fun j => ?_⟩
  by_cases hj : j = 0 <;> simp [coeff_one, hj]

/-- An outer constant keeps the degree of its inner polynomial. -/
theorem constant (f : Polynomial K) : ParameterDegreesLE (C f) 0 f.natDegree := by
  refine ⟨(natDegree_C _).le, fun j => ?_⟩
  by_cases h : j = 0 <;> simp [coeff_C, h]

/-- The outer indeterminate has outer degree one and inner degree zero. -/
theorem X : ParameterDegreesLE (Polynomial.X : Polynomial (Polynomial K)) 1 0 := by
  refine ⟨natDegree_X_le, fun j => ?_⟩
  by_cases h : 1 = j <;> simp [coeff_X, h]

/-- Addition preserves a common pair of bounds. -/
theorem add (hp : ParameterDegreesLE p a b) (hq : ParameterDegreesLE q a b) :
    ParameterDegreesLE (p + q) a b :=
  ⟨(natDegree_add_le _ _).trans (max_le hp.1 hq.1), fun j => by
    rw [coeff_add]
    exact (natDegree_add_le _ _).trans (max_le (hp.2 _) (hq.2 _))⟩

/-- Negation preserves both bounds. -/
theorem neg (hp : ParameterDegreesLE p a b) : ParameterDegreesLE (-p) a b := by
  refine ⟨?_, fun j => ?_⟩
  · rw [natDegree_neg]
    exact hp.1
  · rw [coeff_neg, natDegree_neg]
    exact hp.2 j

/-- Multiplication adds the two degree bounds separately. -/
theorem mul (hp : ParameterDegreesLE p a b) (hq : ParameterDegreesLE q c d) :
    ParameterDegreesLE (p * q) (a + c) (b + d) := by
  refine ⟨(natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1)), fun j => ?_⟩
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    natDegree_mul_le.trans (Nat.add_le_add (hp.2 i.1) (hq.2 i.2))

/-- A finite sum preserves a common pair of bounds. -/
theorem sum {ι : Type*} (S : Finset ι) (f : ι → Polynomial (Polynomial K))
    (hf : ∀ i ∈ S, ParameterDegreesLE (f i) a b) :
    ParameterDegreesLE (∑ i ∈ S, f i) a b := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _ _
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem
      hj))

/-- Integer scalar multiplication preserves both degree bounds. -/
theorem zsmul (z : ℤ) (hp : ParameterDegreesLE p a b) : ParameterDegreesLE (z • p) a b := by
  refine ⟨(natDegree_smul_le _ _).trans hp.1, fun j => ?_⟩
  rw [coeff_smul]
  exact (natDegree_smul_le _ _).trans (hp.2 j)

/-- A nonzero readout must use coefficient addresses within both caps. -/
theorem index_le_of_coeff_ne_zero (hp : ParameterDegreesLE p a b) {i j : ℕ}
    (h : (p.coeff i).coeff j ≠ 0) : i ≤ a ∧ j ≤ b :=
  ⟨(le_natDegree_of_ne_zero (fun he => h (by rw [he, coeff_zero]))).trans hp.1,
    (le_natDegree_of_ne_zero h).trans (hp.2 i)⟩

end ParameterDegreesLE

end PolynomialSystems
