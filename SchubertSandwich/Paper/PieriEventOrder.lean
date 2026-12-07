import SchubertSandwich.Paper.PieriEvents
import Mathlib.Data.Finset.Sort

/-! # Ordering the Pieri position events

The scan key puts opening jobs before the marked cut and closing jobs after it. Recovering the
initial value from the key proves that no two events collide, so the keys order all positions.
-/

namespace Sandwich

open Permanents

private theorem keyValue_site (m site offset phase : ℕ) (hsite : site < m) (hphase : phase < 4) :
    pieriKeyValue m (4 * site + phase, offset) =
      match phase with
      | 0 => 3 * offset
      | 1 => 3 * (2 * m) + 1 + 3 * site + offset
      | 2 => 3 * offset + 2
      | _ => 3 * (2 * m) + 1 + 3 * site + 2 := by
  have hlt : 4 * site + phase < 4 * m := by omega
  have hmod : (4 * site + phase) % 4 = phase := by omega
  have hdiv : (4 * site + phase) / 4 = site := by omega
  simp only [pieriKeyValue, hlt, ↓reduceIte, hmod, hdiv]
  interval_cases phase <;> rfl

/-- Every event's scan key recovers precisely its initial prescribed value. -/
theorem pieriKeyValue_event {m : ℕ} (a : AllocationIntervals m) (event : PieriEvent m) :
    pieriKeyValue m (pieriEventKeyParts a event) = (pieriEventValues m event).val := by
  rcases event with ⟨job, tag⟩ | (final | (⟨site, tag⟩ | ⟨job, tag⟩))
  · rw [pieriEventValues_job]
    fin_cases tag
    · change pieriKeyValue m (4 * (a.left job).val, job.val) = 3 * job.val + 0
      exact keyValue_site m (a.left job).val job.val 0 (a.left job).isLt (by decide)
    · change pieriKeyValue m (4 * m, job.val) = 3 * job.val + 1
      simp only [pieriKeyValue, lt_self_iff_false, ↓reduceIte]
    · change pieriKeyValue m (4 * (a.right job).val + 2, job.val) = 3 * job.val + 2
      exact keyValue_site m (a.right job).val job.val 2 (a.right job).isLt (by decide)
  · have hfinal : final = 0 := Fin.ext (by have := final.isLt; omega)
    subst final
    rw [pieriEventValues_final]
    change pieriKeyValue m (4 * m + 2, 0) = _
    simp only [pieriKeyValue, show ¬4 * m + 2 < 4 * m by omega,
      show 4 * m + 2 ≠ 4 * m by omega, show 4 * m + 2 ≠ 4 * m + 1 by omega, ↓reduceIte]
  · rw [pieriEventValues_site]
    fin_cases tag
    · change pieriKeyValue m (4 * site.val + 1, 0) = _
      exact keyValue_site m site.val 0 1 site.isLt (by decide)
    · change pieriKeyValue m (4 * site.val + 1, 1) = _
      exact keyValue_site m site.val 1 1 site.isLt (by decide)
    · change pieriKeyValue m (4 * site.val + 3, 0) = _
      exact keyValue_site m site.val 0 3 site.isLt (by decide)
  · rw [pieriEventValues_tail]
    change pieriKeyValue m (4 * m + 1, 3 * job.val + tag.val) = _
    simp only [pieriKeyValue, show ¬4 * m + 1 < 4 * m by omega,
      show 4 * m + 1 ≠ 4 * m by omega, ↓reduceIte]
    omega

/-- The coarse scan block and local index distinguish every event. -/
theorem pieriEventKeyParts_injective {m : ℕ} (a : AllocationIntervals m) :
    Function.Injective (pieriEventKeyParts a) := by
  intro left right h
  apply (pieriEventValues m).injective
  apply Fin.ext
  exact (pieriKeyValue_event a left).symm.trans
    ((congrArg (pieriKeyValue m) h).trans (pieriKeyValue_event a right))

/-- One coarse block is wider than every within-block event index. -/
abbrev pieriKeyBase (m : ℕ) : ℕ := 3 * (2 * m) + 3

/-- The natural scan key encodes the coarse block followed by its bounded local index. -/
def pieriEventKey {m : ℕ} (a : AllocationIntervals m) (event : PieriEvent m) : ℕ :=
  (pieriEventKeyParts a event).1 * pieriKeyBase m + (pieriEventKeyParts a event).2

/-- The local component of every event key fits strictly below the encoding base. -/
theorem pieriEventLocal_lt {m : ℕ} (a : AllocationIntervals m) (event : PieriEvent m) :
    (pieriEventKeyParts a event).2 < pieriKeyBase m := by
  rcases event with ⟨job, tag⟩ | (final | (⟨site, tag⟩ | ⟨job, tag⟩))
  · have := job.isLt
    dsimp only [pieriEventKeyParts, pieriKeyBase]
    split_ifs <;> omega
  · dsimp only [pieriEventKeyParts, pieriKeyBase]; omega
  · have := tag.isLt
    dsimp only [pieriEventKeyParts, pieriKeyBase]
    split_ifs <;> omega
  · have := job.isLt
    have := tag.isLt
    dsimp only [pieriEventKeyParts, pieriKeyBase]
    omega

/-- Dividing a key by its base recovers the scan block. -/
theorem pieriEventKey_div {m : ℕ} (a : AllocationIntervals m) (event : PieriEvent m) :
    pieriEventKey a event / pieriKeyBase m = (pieriEventKeyParts a event).1 := by
  have hbase : 0 < pieriKeyBase m := by dsimp only [pieriKeyBase]; omega
  rw [pieriEventKey, Nat.add_comm, Nat.mul_comm]
  rw [Nat.add_mul_div_left _ _ hbase, Nat.div_eq_of_lt (pieriEventLocal_lt a event), Nat.zero_add]

/-- The remainder of a key is its local event index. -/
theorem pieriEventKey_mod {m : ℕ} (a : AllocationIntervals m) (event : PieriEvent m) :
    pieriEventKey a event % pieriKeyBase m = (pieriEventKeyParts a event).2 := by
  rw [pieriEventKey, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (pieriEventLocal_lt a event)]

/-- Each position event has a different natural scan key. -/
theorem pieriEventKey_injective {m : ℕ} (a : AllocationIntervals m) :
    Function.Injective (pieriEventKey a) := by
  intro left right h
  apply pieriEventKeyParts_injective a
  apply Prod.ext
  · simpa only [pieriEventKey_div] using congrArg (fun key => key / pieriKeyBase m) h
  · simpa only [pieriEventKey_mod] using congrArg (fun key => key % pieriKeyBase m) h

/-- Events in an earlier scan block precede every event in a later scan block. -/
theorem pieriEventKey_block_lt {m : ℕ} (a : AllocationIntervals m) (left right : PieriEvent m)
    (hblock : (pieriEventKeyParts a left).1 < (pieriEventKeyParts a right).1) :
    pieriEventKey a left < pieriEventKey a right := by
  have hlocal := pieriEventLocal_lt a left
  have hmul := Nat.mul_le_mul_right (pieriKeyBase m) (Nat.succ_le_of_lt hblock)
  rw [Nat.succ_mul] at hmul
  unfold pieriEventKey
  omega

/-- Within a scan block, events occur in increasing local index order. -/
theorem pieriEventKey_local_lt {m : ℕ} (a : AllocationIntervals m) (left right : PieriEvent m)
    (hblock : (pieriEventKeyParts a left).1 = (pieriEventKeyParts a right).1)
    (hlocal : (pieriEventKeyParts a left).2 < (pieriEventKeyParts a right).2) :
    pieriEventKey a left < pieriEventKey a right := by
  unfold pieriEventKey
  rw [hblock]
  exact Nat.add_lt_add_left hlocal _

end Sandwich
