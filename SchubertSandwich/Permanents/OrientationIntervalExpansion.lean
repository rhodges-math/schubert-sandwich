import SchubertSandwich.Permanents.OrientationIntervalFactors

/-! # The signed graph-to-interval polynomial expansion

An edge interval is the difference of its two block prefixes. Expanding
these differences selects one endpoint of each labelled edge, with the
left selection negative. Each term then has the deadline jobs prescribed
by its indegree vector.
-/

noncomputable section

namespace Permanents

open scoped Classical BigOperators

/-- Each edge interval contributes a prefix difference; the remaining jobs contribute prefixes. -/
theorem orientationInterval_product {V E s : ℕ}
    (endpoints : Fin E → Fin V × Fin V) (b : Fin V → ℕ)
    (horder : ∀ edge, (endpoints edge).1 ≤ (endpoints edge).2) :
    allocationPolynomial (orientationIntervalAllowed s endpoints b) =
      (∏ edge, (allocationPrefix (V * (2 * s))
          (orientationBlockEnd s (endpoints edge).2) -
        allocationPrefix (V * (2 * s)) (orientationBlockEnd s (endpoints edge).1))) *
      ∏ job : DeadlineBlockJob s (fun _ => 0) b,
        allocationPrefix (V * (2 * s)) (job.1.val + 1) := by
  unfold allocationPolynomial
  rw [Fintype.prod_sum_type]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro edge _
    have hord : orientationBlockEnd s (endpoints edge).1 ≤
        orientationBlockEnd s (endpoints edge).2 :=
      Nat.mul_le_mul_right _ (Nat.succ_le_succ (horder edge))
    calc
      _ = ∑ site : Fin (V * (2 * s)), if
          orientationBlockEnd s (endpoints edge).1 ≤ site.val ∧
            site.val < orientationBlockEnd s (endpoints edge).2
            then MvPolynomial.X site else 0 := by
        apply Finset.sum_congr rfl
        intro site _
        by_cases h : orientationBlockEnd s (endpoints edge).1 ≤ site.val ∧
            site.val < orientationBlockEnd s (endpoints edge).2
        · simp only [orientationIntervalAllowed, Sum.elim_inl, h]
        · simp only [orientationIntervalAllowed, Sum.elim_inl, h, ite_false]
      _ = _ := (allocationPrefix_sub _ _ _ hord).symm
  · exact allocationPolynomial_prefix (fun job : DeadlineBlockJob s (fun _ => 0) b => job.1)

/-- The product of the prefix factors and edge differences gives the allocation coefficient. -/
theorem allocationProduct_coefficient {V E s : ℕ}
    (endpoints : Fin E → Fin V × Fin V) (b : Fin V → ℕ)
    (horder : ∀ edge, (endpoints edge).1 ≤ (endpoints edge).2) :
    (Nat.card (CapacityAllocation (orientationIntervalAllowed s endpoints b)
        (deadlineBlockCapacity V s)) : ℤ) =
      ((∏ job : DeadlineBlockJob s (fun _ => 0) b,
          allocationPrefix (V * (2 * s)) (job.1.val + 1)) *
        ∏ edge, (allocationPrefix (V * (2 * s))
            (orientationBlockEnd s (endpoints edge).2) -
          allocationPrefix (V * (2 * s))
            (orientationBlockEnd s (endpoints edge).1))).coeff
          (capacityExponent (deadlineBlockCapacity V s)) := by
  rw [← allocationPolynomial_coeff, orientationInterval_product endpoints b horder]
  exact congrArg (fun p : MvPolynomial (Fin (V * (2 * s))) ℤ =>
    p.coeff (capacityExponent (deadlineBlockCapacity V s))) (mul_comm _ _)

/-- The endpoint-sum product groups directions by their bounded indegree vector. -/
theorem orientationPolynomial_count {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (endpoints : E → V × V) :
    (∏ edge, (MvPolynomial.X (endpoints edge).1 +
      MvPolynomial.X (endpoints edge).2 : MvPolynomial V ℤ)) =
    ∑ β : V → Fin (Fintype.card E + 1),
      MvPolynomial.C (orientationCount endpoints (fun v => (β v).val) : ℤ) *
      ∏ v, MvPolynomial.X v ^ (β v).val := by
  let X : V → MvPolynomial V ℤ := MvPolynomial.X
  let indegrees (direction : E → Bool) (v : V) : Fin (Fintype.card E + 1) :=
    ⟨orientationIndegree endpoints direction v, by
      unfold orientationIndegree
      apply Nat.lt_succ_of_le
      simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using
        (Finset.sum_le_sum (s := (Finset.univ : Finset E))
          (g := fun _ => (1 : ℕ)) (fun e _ => by split_ifs <;> omega))⟩
  let term (β : V → Fin (Fintype.card E + 1)) : MvPolynomial V ℤ :=
    ∏ v, X v ^ (β v).val
  have hfactor :
      (∏ edge, (X (endpoints edge).1 + X (endpoints edge).2)) =
        ∏ edge, ∑ b : Bool, if b then X (endpoints edge).2 else X (endpoints edge).1 := by
    apply Finset.prod_congr rfl
    intro e _
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, add_comm]
  rw [hfactor, Fintype.prod_sum]
  have horient (direction : E → Bool) :
      (∏ edge, if direction edge then X (endpoints edge).2 else X (endpoints edge).1) =
        term (indegrees direction) := by
    have hheads : (∏ edge, if direction edge then X (endpoints edge).2 else X (endpoints edge).1) =
        ∏ edge, X (orientationDestination endpoints direction edge) := by
      apply Finset.prod_congr rfl
      intro edge _
      cases h : direction edge <;> simp only [orientationDestination, h, Bool.false_eq_true,
        ite_false, ite_true]
    rw [hheads, ← Fintype.prod_fiberwise' (orientationDestination endpoints direction) X]
    simp only [Finset.prod_const, Finset.card_univ, term, indegrees,
      orientationIndegree_eq_card, Nat.card_eq_fintype_card]
  simp only [horient]
  rw [← Fintype.sum_fiberwise' indegrees term]
  apply Finset.sum_congr rfl
  intro β _
  have he : Nat.card {direction // indegrees direction = β} =
      orientationCount endpoints (fun v => (β v).val) := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro direction
    constructor
    · intro h v
      exact congrArg Fin.val (congrFun h v)
    · intro h
      funext v
      exact Fin.ext (h v)
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, he, nsmul_eq_mul]
  simp only [map_natCast, term, X]

private theorem sign_product {V : ℕ} (L : ℕ) (β : Fin V → ℕ) :
    (∏ v : Fin V, (if v.val < L then (-1 : ℤ) else 1) ^ β v) =
      (-1 : ℤ) ^ ∑ v : Fin V, if v.val < L then β v else 0 := by
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro v _
  by_cases h : v.val < L
  · simp only [h, ite_true]
  · simp only [h, ite_false, one_pow, pow_zero]

/-- Substituting signed block prefixes and extracting the capacity coefficient gives the
signed sum over indegree vectors. -/
theorem orientationInterval_count_eq_grouped {V E s : ℕ} (hs : 0 < s) (L : ℕ)
    (endpoints : Fin E → Fin V × Fin V) (b : Fin V → ℕ) (hb : ∀ v, b v ≤ 2)
    (hcross : ∀ edge, (endpoints edge).1.val < L ∧ L ≤ (endpoints edge).2.val) :
    (Nat.card (CapacityAllocation (orientationIntervalAllowed s endpoints b)
        (deadlineBlockCapacity V s)) : ℤ) =
      ∑ β : Fin V → Fin (Fintype.card (Fin E) + 1),
        (orientationCount endpoints (fun v => (β v).val) : ℤ) *
          (-1 : ℤ) ^ (∑ v : Fin V, if v.val < L then (β v).val else 0) *
          (Nat.card (deadlineBlockAllocations s (fun v => (β v).val) b) : ℤ) := by
  have horder (edge : Fin E) : (endpoints edge).1 ≤ (endpoints edge).2 := by
    change (endpoints edge).1.val ≤ (endpoints edge).2.val
    have h := hcross edge
    omega
  let P (v : Fin V) := allocationPrefix (V * (2 * s)) (orientationBlockEnd s v)
  let sign (v : Fin V) : ℤ := if v.val < L then -1 else 1
  let eval := MvPolynomial.eval₂Hom MvPolynomial.C (fun v => MvPolynomial.C (sign v) * P v)
  have hexp := congrArg eval (orientationPolynomial_count endpoints)
  simp only [eval, map_prod, map_add, map_sum, map_mul, map_pow, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X'] at hexp
  have hedge (e : Fin E) :
      MvPolynomial.C (sign (endpoints e).1) * P (endpoints e).1 +
        MvPolynomial.C (sign (endpoints e).2) * P (endpoints e).2 =
          P (endpoints e).2 - P (endpoints e).1 := by
    have h := hcross e
    simp only [sign, ite_eq_left h.1, ite_eq_right (not_lt.mpr h.2), map_neg, map_one,
      neg_mul, one_mul, sub_eq_add_neg, add_comm]
  simp only [hedge] at hexp
  rw [← allocationPolynomial_coeff, orientationInterval_product endpoints b horder]
  change ((∏ edge, (P (endpoints edge).2 - P (endpoints edge).1)) * _).coeff _ = _
  rw [hexp, Finset.sum_mul, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro β _
  have hsign :
      (∏ v, (MvPolynomial.C (sign v) * P v) ^ (β v).val) =
        MvPolynomial.C ((-1 : ℤ) ^ ∑ v, if v.val < L then (β v).val else 0) *
          ∏ v, P v ^ (β v).val := by
    simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, sign,
      sign_product L (fun v => (β v).val)]
  rw [hsign]
  let g : ℤ := orientationCount endpoints (fun v => (β v).val)
  let ε : ℤ := (-1 : ℤ) ^ ∑ v : Fin V, if v.val < L then (β v).val else 0
  let p : MvPolynomial (Fin (V * (2 * s))) ℤ := ∏ v, P v ^ (β v).val
  let q : MvPolynomial (Fin (V * (2 * s))) ℤ :=
    ∏ job : DeadlineBlockJob s (fun _ => 0) b, allocationPrefix (V * (2 * s)) (job.1.val + 1)
  change (MvPolynomial.C g * (MvPolynomial.C ε * p) * q).coeff _ = g * ε * _
  have hmul : MvPolynomial.C g * (MvPolynomial.C ε * p) * q =
      MvPolynomial.C (g * ε) * (p * q) := by
    rw [map_mul]
    simp only [mul_assoc]
  rw [hmul, MvPolynomial.coeff_C_mul]
  dsimp only [p, q, P]
  rw [deadlineBlock_polynomial hs _ b hb, allocationPolynomial_coeff]

end Permanents
