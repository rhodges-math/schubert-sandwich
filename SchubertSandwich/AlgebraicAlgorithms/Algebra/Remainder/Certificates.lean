import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.LinearSystem

/-! # Bounded coefficient certificates for consecutive signed remainders -/

namespace PolynomialSystems

open Polynomial

variable {K : Type*} [Field K]

/-- The row transformation from the source pair to two consecutive remainders.
The degree fields control the coefficient bounds for isolating a monic remainder. -/
structure RemainderPair (P Q p q : Polynomial K) where
  /-- The coefficient of P in the older remainder. -/
  a : Polynomial K
  /-- The coefficient of Q in the older remainder. -/
  b : Polynomial K
  /-- The coefficient of P in the current remainder. -/
  c : Polynomial K
  /-- The coefficient of Q in the current remainder. -/
  d : Polynomial K
  /-- The older remainder represented by the first row. -/
  older : a * P + b * Q = p
  /-- The current remainder represented by the second row. -/
  current : c * P + d * Q = q
  /-- Every signed division step preserves the determinant. -/
  determinant : a * d - b * c = 1
  /-- The second coefficient of the current row has nonzero value. -/
  right_ne : d ≠ 0
  /-- The second coefficient degree strictly increases between rows. -/
  right_growth : b.degree < d.degree
  /-- The current second coefficient degree tracks the older remainder degree. -/
  right_degree : p.natDegree + d.natDegree = P.natDegree
  /-- The initial left coefficient vanishes. Thereafter its degree tracks the older remainder. -/
  left_history : (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨
    (c ≠ 0 ∧ a.degree < c.degree ∧ p.natDegree + c.natDegree = Q.natDegree)

/-- The identity transformation is the initial remainder certificate. -/
noncomputable def RemainderPair.initial (P Q : Polynomial K) : RemainderPair P Q P Q where
  a := 1
  b := 0
  c := 0
  d := 1
  older := by simp
  current := by simp
  determinant := by simp
  right_ne := one_ne_zero
  right_growth := by simp
  right_degree := by simp
  left_history := Or.inl ⟨rfl, rfl, rfl, rfl⟩

/-- The signed remainder is the quotient times the divisor minus the dividend. -/
theorem signedRemainder_eq (p q : Polynomial K) : (-p) % q = p / q * q - p := by
  rw [neg_mod]
  calc
    _ = p / q * q - (p / q * q + p % q) := by ring
    _ = _ := by
      have h : p / q * q + p % q = p := by
        simpa only [mul_comm q (p / q)] using EuclideanDomain.div_add_mod p q
      rw [h]

/-- The coefficient bounds for the current row hold at any intermediate degree
strictly below the older remainder degree. -/
theorem RemainderPair.degree_bounds {P Q p q : Polynomial K} (C : RemainderPair P Q p q)
    {j : ℕ} (hj : j < p.natDegree) :
    C.c.degree < (Q.natDegree - j : ℕ) ∧ C.d.degree < (P.natDegree - j : ℕ) := by
  constructor
  · rcases C.left_history with h | ⟨hn, _, h⟩
    · simp [h.2.2.1]
    apply (natDegree_lt_iff_degree_lt hn).mp
    omega
  · apply (natDegree_lt_iff_degree_lt C.right_ne).mp
    have h := C.right_degree
    omega

/-- Advance the certificate in the order of the signed remainder recursion. -/
noncomputable def RemainderPair.advance {P Q p q : Polynomial K} (C : RemainderPair P Q p q)
    (hp : p ≠ 0) (hq : q ≠ 0) (hdeg : q.natDegree < p.natDegree) :
    RemainderPair P Q q ((-p) % q) := by
  let k := p / q
  let left := k * C.c - C.a
  let right := k * C.d - C.b
  have hright := remainder_second_degree_step hp hq C.right_ne hdeg C.right_growth
  change right.natDegree + q.natDegree = p.natDegree + C.d.natDegree at hright
  have hright_lt : C.d.natDegree < right.natDegree := by omega
  have hright_ne : right ≠ 0 := fun hz => by simp [hz] at hright_lt
  have hstep := remainder_matrix_step (P := P) (Q := Q) (k := k) C.determinant
  refine ⟨C.c, C.d, left, right, C.current, ?_, hstep.1, hright_ne,
    degree_lt_degree hright_lt, ?_, ?_⟩
  · rw [hstep.2, C.current, C.older, signedRemainder_eq]
  · have he := C.right_degree
    omega
  · refine Or.inr ?_
    rcases C.left_history with ⟨ha, _, hc, hd⟩ | ⟨hcn, hclt, hcdeg⟩
    · have hleft : left = -1 := by simp [left, ha, hc]
      have hqeq : q = Q := by simpa [hc, hd] using C.current.symm
      simp [hc, hleft, hqeq]
    · have hleft := remainder_second_degree_step hp hq hcn hdeg hclt
      change left.natDegree + q.natDegree = p.natDegree + C.c.natDegree at hleft
      have hlt : C.c.natDegree < left.natDegree := by omega
      have hn : left ≠ 0 := fun hz => by simp [hz] at hlt
      exact ⟨hn, degree_lt_degree hlt, by omega⟩

end PolynomialSystems
