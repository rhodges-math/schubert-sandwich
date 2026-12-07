import SchubertSandwich.PolynomialSystems.Elimination.CoefficientDegrees
import SchubertSandwich.PolynomialSystems.Roadmaps.DeformationCriticalPoints

/-! # Monic coordinate reductions of the sampling polar system -/

namespace PolynomialSystems

open Finset MvPolynomial

variable {K : Type*} [Field K] [CharZero K] {k : ℕ}

/-- The lower part of the sampling pencil when the enclosing height has
high degree `d` and the original polynomial has smaller degree. -/
noncomputable def polarPencilLower (p : MvPolynomial (Fin (k + 1)) K) (b M : K) :
    MvPolynomial (Fin (k + 1)) (Polynomial K) :=
  C (Polynomial.C b) * (∑ i : Fin k, X i.succ ^ 2) - C (Polynomial.C M) +
    C Polynomial.X * MvPolynomial.map Polynomial.C p

/-- The sampling hypersurface is linear in the normalized deformation
parameter, with the pure powers in its parameter-independent part. -/
noncomputable def polarPencil (p : MvPolynomial (Fin (k + 1)) K) (a b M : K) (d : ℕ) :
    MvPolynomial (Fin (k + 1)) (Polynomial K) :=
  C (Polynomial.C a) * (∑ i : Fin (k + 1), X i ^ d) + polarPencilLower p b M

/-- The equation of the hypersurface followed by the derivatives in the
coordinates other than the projection coordinate. -/
noncomputable def polarPencilRows (p : MvPolynomial (Fin (k + 1)) K) (a b M : K) (d : ℕ) :
    Fin (k + 1) → MvPolynomial (Fin (k + 1)) (Polynomial K) :=
  Fin.cons (polarPencil p a b M d) (fun j => pderiv j.succ (polarPencil p a b M d))

omit [CharZero K] in
private theorem hasCoefficientDegreeBound_lower (p : MvPolynomial (Fin (k + 1)) K) (b M : K) :
    HasCoefficientDegreeBound (polarPencilLower p b M) 1 := by
  have hb₀ : HasCoefficientDegreeBound
      (∑ i : Fin k, X i.succ ^ 2 : MvPolynomial (Fin (k + 1)) (Polynomial K)) 0 :=
    HasCoefficientDegreeBound.sum _ _ fun i _ => by
      simpa using (HasCoefficientDegreeBound.X i.succ).pow 2
  have hb : HasCoefficientDegreeBound (C (Polynomial.C b) *
      (∑ i : Fin k, X i.succ ^ 2 : MvPolynomial (Fin (k + 1)) (Polynomial K))) 0 := by
    simpa only [zero_add] using (HasCoefficientDegreeBound.C (Polynomial.C b) (a := 0)
      (by simp)).mul hb₀
  have hleft := hb.sub
    (HasCoefficientDegreeBound.C (Polynomial.C M) (σ := Fin (k + 1)) (a := 0) (by simp))
  have hright := (HasCoefficientDegreeBound.C (Polynomial.X : Polynomial K) (σ := Fin (k + 1))
    (a := 1) (by simp)).mul (HasCoefficientDegreeBound.map_C p)
  simpa only [polarPencilLower, Nat.add_zero, max_self, max_eq_right (Nat.zero_le 1)] using
    hleft.add hright

omit [CharZero K] in
private theorem totalDegree_lower_le (p : MvPolynomial (Fin (k + 1)) K) (b M : K) :
    (polarPencilLower p b M).totalDegree ≤ max 2 p.totalDegree := by
  classical
  have hp : (MvPolynomial.map Polynomial.C p).totalDegree ≤ p.totalDegree := by
    rw [totalDegree, totalDegree]
    apply Finset.sup_mono
    exact MvPolynomial.support_map_subset _ _
  have hquad : (∑ i : Fin k, X i.succ ^ 2 : MvPolynomial (Fin (k + 1)) (Polynomial K)).totalDegree ≤
    2 := by
    apply totalDegree_finsetSum_le
    intro i _
    simp
  have h₁ : (C (Polynomial.C b) *
      (∑ i : Fin k, X i.succ ^ 2 : MvPolynomial (Fin (k + 1)) (Polynomial K))).totalDegree ≤ 2 := by
    refine (totalDegree_mul _ _).trans ?_
    simpa only [totalDegree_C, zero_add] using hquad
  have h₂ : (C Polynomial.X * MvPolynomial.map Polynomial.C p).totalDegree ≤ p.totalDegree := by
    refine (totalDegree_mul _ _).trans ?_
    simpa only [totalDegree_C, zero_add] using hp
  apply (totalDegree_add _ _).trans
  apply max_le
  · refine (totalDegree_sub _ _).trans (max_le (h₁.trans (le_max_left _ _)) ?_)
    rw [totalDegree_C]
    exact Nat.zero_le _
  · exact h₂.trans (le_max_right _ _)

/-- A polar system with a diagonal leading form has an equivalent
monic power system with the same bound on coefficient degrees. -/
theorem exists_polar_power_relations
    (L : MvPolynomial (Fin (k + 1)) (Polynomial K)) {bound : ℕ}
    (hLc : HasCoefficientDegreeBound L bound)
    {a : K} (ha : a ≠ 0) {d : ℕ} (hd : 2 < d) (hLower : L.totalDegree < d) :
    let D : Fin (k + 1) → ℕ := Fin.cons d (fun _ : Fin k => d - 1)
    let P := C (Polynomial.C a) * (∑ i : Fin (k + 1), X i ^ d) + L
    let rows : Fin (k + 1) → MvPolynomial (Fin (k + 1)) (Polynomial K) :=
      Fin.cons P (fun j : Fin k => pderiv j.succ P)
    let I := Ideal.span (Set.range rows)
    ∃ tails : Fin (k + 1) → MvPolynomial (Fin (k + 1)) (Polynomial K),
      (∀ i, (tails i).totalDegree < D i) ∧
      (∀ i, HasCoefficientDegreeBound (tails i) bound) ∧
      (∀ i, X i ^ D i + tails i ∈ I) ∧
      I = Ideal.span (Set.range (fun i => X i ^ D i + tails i)) := by
  classical
  let P := C (Polynomial.C a) * (∑ i : Fin (k + 1), X i ^ d) + L
  let rows : Fin (k + 1) → MvPolynomial (Fin (k + 1)) (Polynomial K) :=
    Fin.cons P (fun j : Fin k => pderiv j.succ P)
  let I := Ideal.span (Set.range rows)
  let U (i : Fin k) := pderiv i.succ L
  let scalar (c : K) : MvPolynomial (Fin (k + 1)) (Polynomial K) := C (Polynomial.C c)
  have hL : L.totalDegree ≤ d - 1 := Nat.le_sub_one_of_lt hLower
  have hdK : (d : K) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hU (i : Fin k) : (U i).totalDegree ≤ d - 1 - 1 :=
    totalDegree_pderiv_le_pred L i.succ hL
  have hweighted (i : Fin k) :
      pderiv i.succ P = scalar (a * (d : K)) * X i.succ ^ (d - 1) + U i := by
    change pderiv i.succ (scalar a * (∑ j : Fin (k + 1), X j ^ d) + L) = _
    rw [map_add, pderiv_C_mul, map_sum, Finset.sum_eq_single i.succ]
    · simp [U, scalar, map_mul, ← mul_assoc]
    · intro j _ hj
      simp [pderiv_X_of_ne hj]
    · simp
  let A := scalar ((d : K)⁻¹)
  let T := L - A * (∑ i : Fin k, X i.succ * U i)
  have hT : T.totalDegree ≤ d - 1 := by
    refine (totalDegree_sub _ _).trans (max_le hL ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [show A.totalDegree = 0 by exact totalDegree_C _, zero_add]
    apply totalDegree_finsetSum_le
    intro i _
    refine (totalDegree_mul _ _).trans ((add_le_add (totalDegree_X i.succ).le (hU i)).trans ?_)
    omega
  let tails : Fin (k + 1) → MvPolynomial (Fin (k + 1)) (Polynomial K) :=
    Fin.cons (scalar a⁻¹ * T) (fun i : Fin k => scalar ((a * (d : K))⁻¹) * U i)
  refine ⟨tails, ?_, ?_, ?_⟩
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · change (scalar a⁻¹ * T).totalDegree < d
      refine (totalDegree_mul _ _).trans_lt ?_
      rw [show (scalar a⁻¹).totalDegree = 0 by exact totalDegree_C _, zero_add]
      exact hT.trans_lt (by omega)
    · change (scalar ((a * (d : K))⁻¹) * U i).totalDegree < d - 1
      refine (totalDegree_mul _ _).trans_lt ?_
      rw [show (scalar ((a * (d : K))⁻¹)).totalDegree = 0 by exact totalDegree_C _, zero_add]
      exact (hU i).trans_lt (by omega)
  · have hc (c : K) : HasCoefficientDegreeBound (scalar c) 0 :=
      HasCoefficientDegreeBound.C _ (by simp)
    have hUc (i : Fin k) : HasCoefficientDegreeBound (U i) bound := hLc.pderiv i.succ
    have hsum : HasCoefficientDegreeBound (∑ i : Fin k, X i.succ * U i) bound :=
      HasCoefficientDegreeBound.sum _ _ fun i _ => by
        simpa using (HasCoefficientDegreeBound.X i.succ).mul (hUc i)
    have hTc : HasCoefficientDegreeBound T bound := by
      simpa only [T, Nat.zero_add, max_self] using hLc.sub ((hc _).mul hsum)
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [tails, Fin.cons_zero, Nat.zero_add] using (hc _).mul hTc
    · simpa only [tails, Fin.cons_succ, Nat.zero_add] using (hc _).mul (hUc i)
  · have hpmem : P ∈ I := Ideal.subset_span (Set.mem_range_self (0 : Fin (k + 1)))
    have hdmem (i : Fin k) : pderiv i.succ P ∈ I :=
      Ideal.subset_span (Set.mem_range_self i.succ)
    have hscalar_mul (c e : K) : scalar c * scalar e = scalar (c * e) := by
      simp [scalar, map_mul]
    have hscalar_one : scalar 1 = 1 := by simp [scalar]
    have hcoord : P - A * (∑ i : Fin k, X i.succ * pderiv i.succ P) =
          scalar a * X 0 ^ d + T := by
        simp only [hweighted, mul_add, sum_add_distrib, mul_add]
        have hfactor :
            A * (∑ i : Fin k, X i.succ * (scalar (a * (d : K)) * X i.succ ^ (d - 1))) =
              scalar a * ∑ i : Fin k, X i.succ ^ d := by
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          have hpow : X i.succ * X i.succ ^ (d - 1) =
              (X i.succ ^ d : MvPolynomial (Fin (k + 1)) (Polynomial K)) := by
            rw [mul_comm, ← pow_succ, Nat.sub_one_add_one_eq_of_pos (by omega)]
          have ha' : A * scalar (a * (d : K)) = scalar a := by
            change scalar ((d : K)⁻¹) * scalar (a * (d : K)) = _
            rw [hscalar_mul]
            congr 1
            field_simp [hdK]
          calc
            _ = (A * scalar (a * (d : K))) * (X i.succ * X i.succ ^ (d - 1)) := by ring
            _ = _ := by rw [ha', hpow]
        rw [hfactor]
        change scalar a * (∑ i : Fin (k + 1), X i ^ d) + L -
          (scalar a * (∑ i : Fin k, X i.succ ^ d) + A * (∑ i : Fin k, X i.succ * U i)) = _
        rw [Fin.sum_univ_succ]
        unfold T
        ring
    let D : Fin (k + 1) → ℕ := Fin.cons d (fun _ : Fin k => d - 1)
    let F (i : Fin (k + 1)) := X i ^ D i + tails i
    have hfI (j : Fin (k + 1)) : F j ∈ I := by
      refine Fin.cases ?_ (fun i => ?_) j
      · have hrow : P - A * (∑ i : Fin k, X i.succ * pderiv i.succ P) ∈ I := I.sub_mem hpmem
          (I.mul_mem_left A (I.sum_mem (fun i _ => I.mul_mem_left (X i.succ) (hdmem i))))
        rw [hcoord] at hrow
        have hmul := I.mul_mem_left (scalar a⁻¹) hrow
        rw [mul_add, ← mul_assoc, hscalar_mul, inv_mul_cancel₀ ha, hscalar_one, one_mul] at hmul
        exact hmul
      · have hmul := I.mul_mem_left (scalar ((a * (d : K))⁻¹)) (hdmem i)
        rw [hweighted, mul_add, ← mul_assoc, hscalar_mul, inv_mul_cancel₀ (mul_ne_zero ha hdK),
          hscalar_one, one_mul] at hmul
        exact hmul
    let J := Ideal.span (Set.range F)
    have hFJ (i : Fin (k + 1)) : F i ∈ J := Ideal.subset_span (Set.mem_range_self i)
    have hderJ (i : Fin k) : pderiv i.succ P ∈ J := by
      have h := J.mul_mem_left (scalar (a * (d : K))) (hFJ i.succ)
      change scalar (a * (d : K)) * (X i.succ ^ (d - 1) + scalar ((a * (d : K))⁻¹) * U i) ∈ J at h
      rw [mul_add, ← mul_assoc, hscalar_mul, mul_inv_cancel₀ (mul_ne_zero ha hdK),
        hscalar_one, one_mul, ← hweighted] at h
      exact h
    have hPJ : P ∈ J := by
      have h := J.mul_mem_left (scalar a) (hFJ 0)
      change scalar a * (X 0 ^ d + scalar a⁻¹ * T) ∈ J at h
      rw [mul_add, ← mul_assoc, hscalar_mul, mul_inv_cancel₀ ha, hscalar_one, one_mul,
        ← hcoord] at h
      have hsumJ : A * (∑ i : Fin k, X i.succ * pderiv i.succ P) ∈ J :=
        J.mul_mem_left A (J.sum_mem (fun i _ => J.mul_mem_left _ (hderJ i)))
      exact sub_add_cancel P _ ▸ J.add_mem h hsumJ
    refine ⟨hfI, le_antisymm ?_ ?_⟩
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Fin.cases hPJ hderJ i
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hfI i

end PolynomialSystems
