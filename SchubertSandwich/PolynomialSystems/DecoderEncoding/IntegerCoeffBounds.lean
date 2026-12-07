import SchubertSandwich.PolynomialSystems.Renegar
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename

/-! # Bounds on the integer coefficients of sparse polynomial expressions -/

namespace PolynomialSystems

open MvPolynomial

/-- The magnitude bound applies separately to every coefficient, including zeros. -/
def CoeffMagnitudeLe {σ : Type*} (p : MvPolynomial σ ℤ) (bound : ℕ) : Prop :=
  ∀ m, (p.coeff m).natAbs ≤ bound

namespace CoeffMagnitudeLe

variable {σ κ : Type*} {p q : MvPolynomial σ ℤ} {a b : ℕ}

/-- The same coefficients satisfy any larger bound. -/
theorem mono (hp : CoeffMagnitudeLe p a) (h : a ≤ b) : CoeffMagnitudeLe p b :=
  fun m => (hp m).trans h

/-- A monomial has at most one nonzero coefficient. -/
theorem monomial (m : σ →₀ ℕ) (t : ℤ) : CoeffMagnitudeLe (MvPolynomial.monomial m t) t.natAbs := by
  classical
  intro s
  rw [coeff_monomial]
  split <;> simp

/-- A constant has precisely the bound of its constant coefficient. -/
theorem constant (t : ℤ) : CoeffMagnitudeLe (C (σ := σ) t) t.natAbs := monomial 0 t

/-- A coordinate monomial has coefficient at most one. -/
theorem coordinate (i : σ) : CoeffMagnitudeLe (X (R := ℤ) i) 1 := monomial _ 1

/-- A squared coordinate has coefficient at most one. -/
theorem square (i : σ) : CoeffMagnitudeLe (X (R := ℤ) i ^ 2) 1 := by
  rw [X_pow_eq_monomial]
  exact monomial _ 1

/-- A product of two coordinate variables is one monomial. -/
theorem variables_mul (i j : σ) : CoeffMagnitudeLe (X (R := ℤ) i * X j) 1 := by
  simp only [MvPolynomial.X, monomial_mul_monomial, one_mul]
  exact monomial _ 1

/-- Adding polynomials adds their coefficient bounds. -/
theorem add (hp : CoeffMagnitudeLe p a) (hq : CoeffMagnitudeLe q b) :
    CoeffMagnitudeLe (p + q) (a + b) := by
  intro m
  rw [show (p + q).coeff m = p.coeff m + q.coeff m by simp]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hp m) (hq m))

/-- Subtracting polynomials adds their coefficient bounds. -/
theorem sub (hp : CoeffMagnitudeLe p a) (hq : CoeffMagnitudeLe q b) :
    CoeffMagnitudeLe (p - q) (a + b) := by
  intro m
  rw [coeff_sub, sub_eq_add_neg]
  exact (Int.natAbs_add_le _ _).trans (by simpa using Nat.add_le_add (hp m) (hq m))

/-- Multiplication by an integer constant scales the bound by its magnitude. -/
theorem mul_constant (t : ℤ) (hp : CoeffMagnitudeLe p a) :
    CoeffMagnitudeLe (C t * p) (t.natAbs * a) := by
  intro m
  rw [coeff_C_mul, Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ (hp m)

/-- A finite sum of polynomials has the sum of their individual coefficient bounds. -/
theorem sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (b : ι → ℕ)
    (h : ∀ i ∈ s, CoeffMagnitudeLe (f i) (b i)) :
    CoeffMagnitudeLe (∑ i ∈ s, f i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [CoeffMagnitudeLe]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Distinct variable labels can be embedded without changing coefficients. -/
theorem rename (f : σ → κ) (hf : Function.Injective f) (hp : CoeffMagnitudeLe p a) :
    CoeffMagnitudeLe (MvPolynomial.rename f p) a := by
  intro m
  by_cases h : (MvPolynomial.rename f p).coeff m = 0
  · simp [h]
  · obtain ⟨s, rfl, _⟩ := coeff_rename_ne_zero f p m h
    rw [coeff_rename_mapDomain f hf]
    exact hp s

/-- A strict power-of-two bound gives a binary coefficient width, with one bit for zero. -/
theorem width_le {U : ℕ} (hU : 0 < U) (hp : CoeffMagnitudeLe p a) (h : a < 2 ^ U) (m : σ →₀ ℕ) :
    integerMagnitudeWidth (p.coeff m) ≤ U := by
  unfold integerMagnitudeWidth
  by_cases hz : (p.coeff m).natAbs = 0
  · simpa only [hz, Nat.log2_zero, zero_add] using Nat.succ_le_of_lt hU
  · exact Nat.succ_le_of_lt ((Nat.log2_lt hz).2 ((hp m).trans_lt h))

end CoeffMagnitudeLe

end PolynomialSystems
