import SchubertSandwich.Paper.PieriNatural
import SchubertSandwich.Paper.PieriPermutations
import SchubertSandwich.Encodings.FiniteCodeOrder

/-! # Relating natural Pieri readers to the finite construction

Initial values enumerate the position events, so a bounded natural prefix count is the exact
finite key rank. The first-crossing search therefore recovers each numbered position's event.
-/

noncomputable section

namespace Sandwich

open Permanents Encodings
open scoped Classical

variable {m : ℕ} (a : AllocationIntervals m) (left right : ℕ → ℕ)
  (hleft : ∀ job : Fin (2 * m), left job.val = (a.left job).val)
  (hright : ∀ job : Fin (2 * m), right job.val = (a.right job).val)

include hleft hright

/-- The natural event reader recovers the prescribed finite scan block and local index. -/
theorem pieriNaturalKeyParts_event (event : PieriEvent m) :
    pieriNaturalKeyParts m left right (pieriEventValues m event).val =
      pieriEventKeyParts a event := by
  rcases event with ⟨job, tag⟩ | (final | (⟨site, tag⟩ | ⟨job, tag⟩))
  · rw [pieriEventValues_job]
    have hi := job.isLt
    have ht := tag.isLt
    have hmarked : 3 * job.val + tag.val < 3 * (2 * m) := by omega
    have hdiv : (3 * job.val + tag.val) / 3 = job.val := by omega
    have hmod : (3 * job.val + tag.val) % 3 = tag.val := by omega
    simp only [pieriNaturalKeyParts, hmarked, ↓reduceIte, hdiv, hmod,
      hleft job, hright job, pieriEventKeyParts]
  · have heq : final = 0 := Fin.ext (by have := final.isLt; omega)
    subst final
    rw [pieriEventValues_final]
    simp only [pieriNaturalKeyParts, pieriEventKeyParts, lt_self_iff_false, ↓reduceIte]
  · rw [pieriEventValues_site]
    have hi := site.isLt
    have ht := tag.isLt
    have hmarked : ¬3 * (2 * m) + 1 + 3 * site.val + tag.val < 3 * (2 * m) := by omega
    have hfinal : 3 * (2 * m) + 1 + 3 * site.val + tag.val ≠ 3 * (2 * m) := by omega
    have hsite : 3 * (2 * m) + 1 + 3 * site.val + tag.val < 3 * (2 * m) + 1 + 3 * m := by omega
    have hsub : 3 * (2 * m) + 1 + 3 * site.val + tag.val - (3 * (2 * m) + 1) =
        3 * site.val + tag.val := by omega
    have hdiv : (3 * site.val + tag.val) / 3 = site.val := by omega
    have hmod : (3 * site.val + tag.val) % 3 = tag.val := by omega
    simp only [pieriNaturalKeyParts, hmarked, hfinal, hsite, ↓reduceIte, hsub, hdiv, hmod,
      pieriEventKeyParts]
  · rw [pieriEventValues_tail]
    have hi := job.isLt
    have ht := tag.isLt
    have hmarked : ¬3 * (2 * m) + 1 + 3 * m + 3 * job.val + tag.val < 3 * (2 * m) := by omega
    have hfinal : 3 * (2 * m) + 1 + 3 * m + 3 * job.val + tag.val ≠ 3 * (2 * m) := by omega
    have hsite : ¬3 * (2 * m) + 1 + 3 * m + 3 * job.val + tag.val <
        3 * (2 * m) + 1 + 3 * m := by omega
    have hsub : 3 * (2 * m) + 1 + 3 * m + 3 * job.val + tag.val -
        (3 * (2 * m) + 1 + 3 * m) = 3 * job.val + tag.val := by omega
    simp only [pieriNaturalKeyParts, hmarked, hfinal, hsite, ↓reduceIte, hsub, pieriEventKeyParts]

/-- The executable natural key equals the key of every prescribed finite event. -/
theorem pieriNaturalKey_event (event : PieriEvent m) :
    pieriNaturalKey m left right (pieriEventValues m event).val = pieriEventKey a event := by
  simp only [pieriNaturalKey, pieriEventKey, pieriNaturalKeyParts_event a left right hleft hright]

/-- Natural prefix counting is the cardinality of the corresponding finite event prefix. -/
theorem pieriNaturalPrefix_eq (threshold : ℕ) :
    pieriNaturalPrefix m left right threshold =
      Fintype.card {event : PieriEvent m // pieriEventKey a event < threshold} := by
  let values : Finset ℕ := (Finset.range (pieriRank m)).filter
    (fun value => pieriNaturalKey m left right value < threshold)
  let bounded : {value : Fin (pieriRank m) // pieriNaturalKey m left right value.val < threshold} ≃
      ↥values :=
    { toFun := fun value => ⟨value.val.val,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr value.val.isLt, value.property⟩⟩
      invFun := fun value => ⟨⟨value.val,
        Finset.mem_range.mp (Finset.mem_filter.mp value.property).1⟩,
          (Finset.mem_filter.mp value.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change values.card = _
  rw [← Fintype.card_coe, ← Fintype.card_congr bounded]
  have encoded := (pieriEventValues m).subtypeEquivOfSubtype
    (p := fun value : Fin (pieriRank m) => pieriNaturalKey m left right value.val < threshold)
  rw [← Fintype.card_congr encoded]
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight (fun event => by
    rw [pieriNaturalKey_event a left right hleft hright])

omit hleft hright in
private theorem key_mono : StrictMono (fun row =>
    pieriEventKey a ((pieriNumbering a).symm row)) := by
  intro row column h
  apply (pieriNumbering_lt_iff a _ _).mp
  simpa only [Equiv.apply_symm_apply] using h

/-- The executable prefix count of an event's key is exactly that event's numbered position. -/
theorem pieriNaturalPrefix_at_event (event : PieriEvent m) :
    pieriNaturalPrefix m left right (pieriEventKey a event) = (pieriNumbering a event).val := by
  rw [pieriNaturalPrefix_eq a left right hleft hright]
  have h := finiteCode_prefixCard (pieriNumbering a).symm (pieriEventKey a)
    (key_mono a) (pieriNumbering a event)
  simpa only [Equiv.symm_apply_apply] using h

omit left right hleft hright in
/-- The complete finite scan range contains every event key. -/
theorem pieriEventKey_lt_bound (event : PieriEvent m) :
    pieriEventKey a event < pieriKeyBound m := by
  have hblock : (pieriEventKeyParts a event).1 < 4 * m + 3 := by
    rcases event with ⟨job, tag⟩ | (final | (⟨site, tag⟩ | ⟨job, tag⟩))
    · have hl := (a.left job).isLt
      have hr := (a.right job).isLt
      dsimp only [pieriEventKeyParts]
      split_ifs <;> omega
    · dsimp only [pieriEventKeyParts]; omega
    · have hsite := site.isLt
      dsimp only [pieriEventKeyParts]
      split_ifs <;> omega
    · dsimp only [pieriEventKeyParts]; omega
  have hlocal := pieriEventLocal_lt a event
  have hmul := Nat.mul_le_mul_right (pieriKeyBase m) (Nat.succ_le_of_lt hblock)
  rw [Nat.succ_mul] at hmul
  dsimp only [pieriEventKey, pieriKeyBound]
  omega

/-- The bounded first-crossing search recovers the finite event of any numbered row. -/
theorem pieriNaturalKeyAt_eq (row : Fin (pieriRank m)) :
    pieriNaturalKeyAt m left right row.val =
      pieriEventKey a ((pieriNumbering a).symm row) := by
  simp only [pieriNaturalKeyAt, pieriNaturalPrefix_eq a left right hleft hright]
  exact finiteCode_eq_scan (pieriNumbering a).symm (pieriEventKey a) (key_mono a)
    (pieriKeyBound m) (pieriEventKey_lt_bound a) row

/-- The uniform natural-index initial reader computes precisely the finite initial permutation. -/
theorem pieriNaturalInitial_eq (row : Fin (pieriRank m)) :
    pieriNaturalInitial m left right row.val = (pieriInitial a row).val := by
  rw [pieriNaturalInitial, pieriNaturalKeyAt_eq a left right hleft hright,
    pieriEventKey_div, pieriEventKey_mod]
  exact pieriKeyValue_event a ((pieriNumbering a).symm row)

end Sandwich
