import SchubertSandwich.Permanents.OrientationIntervalCongruence

/-! # Sizes and interval validity of the capacity-two construction

The edge count equals the total removed target multiplicity, so the
original jobs fill the original total capacity. Adding the singleton jobs
then gives exactly twice the site count many labelled jobs.
-/

noncomputable section

namespace Permanents

open scoped Classical BigOperators

/-- Before raising capacities, the job count equals the original total site capacity. -/
theorem orientationInterval_job_card {V E s : ℕ} (hs : 0 < s) (b : Fin V → ℕ)
    (hb : ∀ v, b v ≤ 2) (hbalance : ∑ v, b v = E) :
    Fintype.card (OrientationIntervalJob (E := E) s b) =
      ∑ site, deadlineBlockCapacity V s site := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  apply Int.ofNat_inj.mp
  push_cast
  simp_rw [deadlineBlockMultiplicity_cast (fun _ => 0) b hb]
  rw [Finset.sum_add_distrib, sum_blockDeadlineExcess (by omega)]
  simp only [Nat.cast_zero, zero_sub, Finset.sum_neg_distrib]
  have he : (∑ v, (b v : ℤ)) = E := by exact_mod_cast hbalance
  rw [he]
  ring

/-- Adding the singleton jobs gives exactly two jobs for every final site. -/
theorem orientationTwo_job_card {V E s : ℕ} (hs : 0 < s) (b : Fin V → ℕ)
    (hb : ∀ v, b v ≤ 2) (hbalance : ∑ v, b v = E) :
    Fintype.card (OrientationTwoJob (E := E) s b) = 2 * (V * (2 * s)) := by
  rw [Fintype.card_sum, orientationInterval_job_card hs b hb hbalance,
    Fintype.card_subtype, Finset.card_filter, ← Finset.sum_add_distrib]
  have hcap (site : Fin (V * (2 * s))) :
      deadlineBlockCapacity V s site +
        (if deadlineBlockCapacity V s site = 1 then 1 else 0) = 2 := by
    unfold deadlineBlockCapacity deadlineLocalCapacity
    split_ifs <;> norm_num at *
  simp only [hcap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- Every final job interval is nonempty when edge endpoints are strictly ordered. -/
theorem orientationTwo_nonempty {V E s : ℕ} (hs : 0 < s)
    (endpoints : Fin E → Fin V × Fin V) (b : Fin V → ℕ)
    (horder : ∀ edge, (endpoints edge).1 < (endpoints edge).2)
    (job : OrientationTwoJob (E := E) s b) :
    orientationTwoLeft s endpoints job < orientationTwoRight s endpoints job := by
  cases job with
  | inl job =>
      cases job with
      | inl edge =>
          exact Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ (horder edge)) (by omega)
      | inr job => exact Nat.zero_lt_succ _
  | inr job => exact Nat.lt_succ_self _

end Permanents
