import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Leaf.ScheduleLayout
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.TernaryPosition
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Construction.Cramer

/-! # The addressed one-coordinate powers read the exact root moments -/

namespace RelativizedClasses

open PolynomialSystems Polynomial
open scoped Polynomial BigOperators

/-- Raise just the named test to the given power. A padding coordinate is absent. -/
def recoveryLeafExponent {m : ℕ} (leaf : ℕ) (power : Fin 3) : Fin m → Fin 3 :=
  fun i => if i.val = leaf then power else 0

private theorem recoveryLeafSupport_single {m leaf : ℕ} {power : Fin 3} (h : leaf < m)
    (hp : power ≠ 0) :
    ternaryQuerySupport (recoveryLeafExponent (m := m) leaf power) = {⟨leaf, h⟩} := by
  ext i
  rw [ternaryQuerySupport, Finset.mem_filter, Finset.mem_singleton]
  have he : i = (⟨leaf, h⟩ : Fin m) ↔ i.val = leaf := Fin.ext_iff
  rw [he]
  by_cases hi : i.val = leaf <;> simp [recoveryLeafExponent, hi, hp]

private theorem recoveryLeafExponent_zero {m leaf : ℕ} {power : Fin 3} (h : ¬ (leaf < m
    ∧ power ≠ 0)) :
    recoveryLeafExponent (m := m) leaf power = fun _ => 0 := by
  funext i
  unfold recoveryLeafExponent
  by_cases hi : i.val = leaf
  · rw [ite_eq_left hi]
    by_contra hp
    exact h ⟨hi ▸ i.isLt, hp⟩
  · rw [ite_eq_right hi]

private theorem recoveryLeafSupport_empty {m leaf : ℕ} {power : Fin 3} (h : ¬ (leaf < m
    ∧ power ≠ 0)) :
    ternaryQuerySupport (recoveryLeafExponent (m := m) leaf power) = ∅ := by
  rw [recoveryLeafExponent_zero h]
  simp [ternaryQuerySupport]

private theorem recoveryLeafSupport_bound (D m leaf : ℕ) (power : Fin 3) :
    (ternaryQuerySupport (recoveryLeafExponent (m := m) leaf power)).card ≤ sparseSturmSupport
      D := by
  by_cases h : leaf < m ∧ power ≠ 0
  · rw [recoveryLeafSupport_single h.1 h.2, Finset.card_singleton]
    unfold sparseSturmSupport
    have h := le_max_left 1 (Nat.log 2 D)
    omega
  · rw [recoveryLeafSupport_empty h, Finset.card_empty]
    exact Nat.zero_le _

/-- The computed leaf key equals the sparse query identifier of the corresponding singleton exponent
vector. -/
theorem recoveryLeafKey_eq_sparse (D m leaf : ℕ) (power : Fin 3) :
    let e := recoveryLeafExponent (m := m) leaf power
    (sparseSturmQueryId D e (recoveryLeafSupport_bound D m leaf power)).val =
      recoveryLeafKey m D leaf power.val := by
  intro e
  let hSupport := recoveryLeafSupport_bound D m leaf power
  change (sparseSturmQueryId D e hSupport).val = _
  rw [sparseSturmQueryId_val, sparseTernaryQueryOrdinal_val]
  have hZero : power.val = 0 ↔ power = 0 :=
    ⟨fun he => Fin.ext he, fun he => congrArg Fin.val he⟩
  unfold recoveryLeafKey
  by_cases h : leaf < m ∧ power ≠ 0
  · rw [ite_eq_left (show leaf < m ∧ power.val ≠ 0 from ⟨h.1, fun hz => h.2 (hZero.mp hz)⟩)]
    let i : Fin m := ⟨leaf, h.1⟩
    have hCard : (ternaryQuerySupport e).card = 1 := by
      rw [recoveryLeafSupport_single h.1 h.2, Finset.card_singleton]
    have hi : i ∈ ternaryQuerySupport e := by
      rw [recoveryLeafSupport_single h.1 h.2]
      exact Finset.mem_singleton_self _
    have hOne : 1 ≤ sparseSturmSupport D := by
      have hs : (ternaryQuerySupport e).card ≤ sparseSturmSupport D := hSupport
      rw [hCard] at hs
      exact hs
    have hPos : 0 < sparseSturmSupport D := Nat.zero_lt_one.trans_le hOne
    let j : Fin (sparseSturmSupport D) := ⟨0, hPos⟩
    have hj : (ternarySupportRank e i hi).castLE hSupport = j := Fin.ext (by
      simp only [Fin.val_castLE, j]
      have hn := (ternarySupportRank e i hi).isLt
      omega)
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [← hj, sparseTernaryQueryEncode_getElem_rank]
      have hEval : e i = power := by simp [e, recoveryLeafExponent, i]
      rw [hEval]
      simp only [sparseTernarySlotDigit, i, Fin.val_castLE]
      have hr : (ternarySupportRank e i hi).val = 0 := congrArg Fin.val hj
      rw [hr, Nat.sub_zero]
      congr 1
      fin_cases power <;> first | exact (h.2 rfl).elim | (simp [Bool.toNat]; omega)
    · intro z _ hz
      have hn : 0 < z.val := Nat.pos_of_ne_zero (fun he => hz (Fin.ext he))
      rw [sparseTernaryQueryEncode_padding e hSupport z (by rw [hCard]; exact Nat.succ_le_of_lt hn)]
      simp only [sparseTernarySlotDigit, zero_mul]
  · rw [ite_eq_right (fun hz => h ⟨hz.1, fun he => hz.2 (hZero.mpr he)⟩)]
    have hc : (ternaryQuerySupport e).card = 0 := by
      rw [recoveryLeafSupport_empty h, Finset.card_empty]
    apply Finset.sum_eq_zero
    intro i _
    rw [sparseTernaryQueryEncode_padding e hSupport i (by rw [hc]; exact Nat.zero_le _)]
    simp only [sparseTernarySlotDigit, zero_mul]

/-- The test profile extends to the complete binary leaf bank by constant positive signs. -/
noncomputable def recoveryLeafSampleSign {R : Type*} [CommRing R] {m : ℕ}
    (f : R →+* ℝ) (tests : Fin m → R[X]) (leaf : ℕ) (x : ℝ) : SignType :=
  if h : leaf < m then SignType.sign (((tests ⟨leaf, h⟩).map f).eval x) else .pos

/-- The three powers of one sign provide the three one-test right-hand sides. -/
noncomputable def recoveryLeafCounts {X : Type*} [Fintype X] (s : X → SignType) (power
    : Fin 3) : ℤ :=
  ∑ x, (signedInteger (s x)) ^ power.val

private theorem recoveryLeafCounts_eq_signMoment {R : Type*} [CommRing R] {m : ℕ}
    (f : R →+* ℝ) (tests : Fin m → R[X]) (samples : Finset ℝ) (leaf : ℕ) (power : Fin 3) :
    signMoment samples (fun x i => SignType.sign (((tests i).map f).eval x))
        (recoveryLeafExponent (m := m) leaf power) =
      recoveryLeafCounts (fun x : samples => recoveryLeafSampleSign f tests leaf x.val) power := by
  unfold signMoment recoveryLeafCounts
  rw [Finset.sum_coe_sort samples (fun x : ℝ =>
    (signedInteger (recoveryLeafSampleSign f tests leaf x)) ^ power.val)]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : leaf < m
  · let i : Fin m := ⟨leaf, h⟩
    rw [recoveryLeafSampleSign, dite_eq_left h]
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
    · simp only [recoveryLeafExponent, i, ite_true]
    · intro j _ hj
      have hn : j.val ≠ leaf := fun he => hj (Fin.ext he)
      simp only [recoveryLeafExponent, hn, ite_false, Fin.val_zero, pow_zero]
  · have he : recoveryLeafExponent (m := m) leaf power = fun _ => 0 :=
      recoveryLeafExponent_zero (fun hp => h hp.1)
    simp only [he, Fin.val_zero, pow_zero, Finset.prod_const_one, recoveryLeafSampleSign,
      dite_eq_right h]
    have hp : signedInteger .pos = 1 := by decide
    rw [hp, one_pow]

/-- One lookup of the padded sparse word bank produces the correct modular leaf moment. -/
theorem recoveryLeafWord_eq_counts {R : Type*} [CommRing R] {m D t : ℕ}
    (f : R →+* ℝ) (p : R[X]) (tests : Fin m → R[X]) (q : ℕ)
    (hSize : sparseSturmQueryCount m D ≤ 2 ^ t) (leaf : ℕ) (power : Fin 3) :
    ∃ j : Fin (2 ^ t), j.val = recoveryLeafKey m D leaf power.val ∧
      sturmSparseMomentWords (D := D) f p tests q t j =
        (recoveryLeafCounts (fun x : (p.map f).roots.toFinset => recoveryLeafSampleSign f
          tests leaf x.val)
          power : ℤ) := by
  let e := recoveryLeafExponent (m := m) leaf power
  let hs := recoveryLeafSupport_bound D m leaf power
  refine ⟨sturmSparseMomentKey hSize e hs, recoveryLeafKey_eq_sparse D m leaf power, ?_⟩
  rw [sturmSparseMomentWords_key_unconditional f p tests q hSize e hs]
  exact congrArg (fun z : ℤ => (z : ZMod (2 ^ (2 ^ q))))
    (recoveryLeafCounts_eq_signMoment f tests (p.map f).roots.toFinset leaf power)

end RelativizedClasses
