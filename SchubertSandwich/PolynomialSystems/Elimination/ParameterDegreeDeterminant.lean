import SchubertSandwich.PolynomialSystems.Elimination.ParameterDegreeBounds

/-! # Coefficientwise parameter bounds through a symbolic determinant -/

namespace PolynomialSystems

open MvPolynomial

variable {K σ : Type*} [CommRing K]

/-- Each coefficient in the variables has the same two parameter degree caps. -/
def CoeffParameterDegreesLE (p : MvPolynomial σ (Polynomial (Polynomial K))) (a b : ℕ) : Prop :=
  ∀ e, ParameterDegreesLE (p.coeff e) a b

namespace CoeffParameterDegreesLE

variable {p q : MvPolynomial σ (Polynomial (Polynomial K))} {a b c d : ℕ}

/-- Both bounds can be weakened simultaneously for all coefficients. -/
theorem mono (hp : CoeffParameterDegreesLE p a b) (ha : a ≤ c) (hb : b ≤ d) :
    CoeffParameterDegreesLE p c d := fun e => (hp e).mono ha hb

/-- A constant multivariate polynomial inherits the parameter bounds of its coefficient. -/
theorem constant (f : Polynomial (Polynomial K)) (h : ParameterDegreesLE f a b) :
    CoeffParameterDegreesLE (C f : MvPolynomial σ _) a b := by
  classical
  intro e
  rw [coeff_C]
  split
  · exact h
  · exact ParameterDegreesLE.zero _ _

/-- A coordinate indeterminate is constant in the two deformation parameters. -/
theorem coord (i : σ) : CoeffParameterDegreesLE (X i : MvPolynomial σ (Polynomial (Polynomial K)))
  0 0 := by
  classical
  intro e
  rw [coeff_X]
  split
  · exact ParameterDegreesLE.one
  · exact ParameterDegreesLE.zero _ _

/-- Multiplication adds the two parameter bounds for every multivariate coefficient. -/
theorem mul (hp : CoeffParameterDegreesLE p a b) (hq : CoeffParameterDegreesLE q c d) :
    CoeffParameterDegreesLE (p * q) (a + c) (b + d) := by
  classical
  intro e
  rw [coeff_mul]
  exact ParameterDegreesLE.sum _ _ (fun i _ => (hp i.1).mul (hq i.2))

/-- Addition preserves the common parameter bounds of the coefficients. -/
theorem add (hp : CoeffParameterDegreesLE p a b) (hq : CoeffParameterDegreesLE q a b) :
    CoeffParameterDegreesLE (p + q) a b := by
  intro e
  change ParameterDegreesLE (p.coeff e + q.coeff e) a b
  exact (hp e).add (hq e)

/-- Subtraction preserves the common parameter bounds of the coefficients. -/
theorem sub (hp : CoeffParameterDegreesLE p a b) (hq : CoeffParameterDegreesLE q a b) :
    CoeffParameterDegreesLE (p - q) a b := by
  intro e
  rw [coeff_sub, sub_eq_add_neg]
  exact (hp e).add (hq e).neg

/-- A finite sum preserves a common pair of coefficient bounds. -/
theorem sum {ι : Type*} (S : Finset ι) (f : ι → MvPolynomial σ (Polynomial (Polynomial K)))
    (hf : ∀ i ∈ S, CoeffParameterDegreesLE (f i) a b) :
    CoeffParameterDegreesLE (∑ i ∈ S, f i) a b := by
  intro e
  rw [coeff_sum]
  exact ParameterDegreesLE.sum _ _ (fun i hi => hf i hi e)

/-- A finite product multiplies each common bound by the number of factors. -/
theorem prod {ι : Type*} (S : Finset ι) (f : ι → MvPolynomial σ (Polynomial (Polynomial K)))
    (hf : ∀ i ∈ S, CoeffParameterDegreesLE (f i) a b) :
    CoeffParameterDegreesLE (∏ i ∈ S, f i) (S.card * a) (S.card * b) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, Nat.zero_mul, Nat.zero_mul, ← map_one C]
    exact constant 1 ParameterDegreesLE.one
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.succ_mul]
    have h := (hf i (Finset.mem_insert_self _ _)).mul (ih fun j hj => hf j
      (Finset.mem_insert_of_mem hj))
    rwa [Nat.add_comm a, Nat.add_comm b] at h

/-- Multiplying the common entry bounds by the determinant dimension bounds
each of its two parameter indices. -/
theorem det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (MvPolynomial σ (Polynomial (Polynomial K))))
    (hA : ∀ i j, CoeffParameterDegreesLE (A i j) a b) :
    CoeffParameterDegreesLE A.det (Fintype.card ι * a) (Fintype.card ι * b) := by
  rw [Matrix.det_apply]
  apply sum
  intro π _ e
  rw [coeff_smul]
  have h := (prod Finset.univ (fun i => A (π i) i) (fun i _ => hA _ _)) e
  rw [Finset.card_univ] at h
  exact h.zsmul (π.sign : ℤ)

end CoeffParameterDegreesLE

end PolynomialSystems
