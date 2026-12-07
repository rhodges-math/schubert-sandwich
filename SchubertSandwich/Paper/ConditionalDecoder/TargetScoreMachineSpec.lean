import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.BinaryKeyMinimum
import SchubertSandwich.Paper.ConditionalDecoder.TargetScoreMachine

/-! # The compact scans recover the paper's pivot and gap -/

namespace Sandwich

open Encodings Complexity RelativizedClasses

private theorem fromBitsLE_replicate_true (width : ℕ) :
    Nat.fromBitsLE (List.replicate width true) = 2 ^ width - 1 := by
  induction width with
  | zero => rfl
  | succ width ih =>
    rw [List.replicate_succ, Nat.fromBitsLE_cons, ih, pow_succ]
    have hp : 0 < (2 : ℕ) ^ width := Nat.pow_pos (by decide)
    change 1 + 2 * ((2 : ℕ) ^ width - 1) = (2 : ℕ) ^ width * 2 - 1
    omega

private theorem scoreKey_injective {d : ℕ} (m : Fin d → ℕ) (s : ℕ) :
    Function.Injective (fun i : Fin d => d * targetScore m s i + i.val) := by
  intro i j he
  apply Fin.ext
  have h := congrArg (fun x => x % d) he
  simpa only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt i.isLt,
    Nat.mod_eq_of_lt j.isLt] using h

/-- On a finite table of normal bins, the compact result equals the two finite score minima. -/
theorem targetScoreScanWords_eq {d : ℕ} (hd : 2 ≤ d) (width s : ℕ) (m : Fin d → ℕ)
    (bins : ℕ → List Bool) (hbins : ∀ i : Fin d, Nat.fromBitsLE (bins i.val) = m i)
    (hwidth : ∀ i : Fin d, d * targetScore m s i + i.val < 2 ^ width) :
    (targetScoreScanWords width d s.bits bins).1 = (targetScoreScans m s).1.bits ∧
      (targetScoreScanWords width d s.bits bins).2 = (targetScoreScans m s).2.bits := by
  let key := targetScoreKeyWord d s.bits bins
  let keyVal (i : Fin d) := d * targetScore m s i + i.val
  let init := List.replicate width true
  have heq (i : Fin d) : Nat.fromBitsLE (key i.val) = keyVal i := by
    simp only [key, keyVal, targetScoreKeyWord, targetScore, targetCoordinateNumber,
      Nat.fromBitsLE_bits, hbins]
  have hlen (i : ℕ) (hi : i < d) : (key i).length ≤ width := by
    let j : Fin d := ⟨i, hi⟩
    have hraw : key i = (keyVal j).bits := by
      unfold key targetScoreKeyWord
      simp only [keyVal, j, targetScore, targetCoordinateNumber, Nat.fromBitsLE_bits,
        hbins j]
    rw [hraw, Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (hwidth j)
  have hinit (i : Fin d) : keyVal i ≤ Nat.fromBitsLE init := by
    simp only [init, fromBitsLE_replicate_true]
    exact Nat.le_sub_one_of_lt (hwidth i)
  let keys := (List.finRange d).map keyVal
  let zero : Fin d := ⟨0, by omega⟩
  let one : Fin d := ⟨1, by omega⟩
  have hmem (i : Fin d) : keyVal i ∈ keys :=
    List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  obtain ⟨first, hfirst⟩ := Option.isSome_iff_exists.mp
    (show keys.min?.isSome by
      rw [List.isSome_min?_iff]
      exact List.ne_nil_of_mem (hmem zero))
  obtain ⟨i, _, hival⟩ := List.mem_map.mp (List.min?_mem hfirst)
  have hfirstRead : Nat.fromBitsLE (binaryKeyScan width d key (fun _ => True) init) = first := by
    refine binaryKeyScan_eq_min key (fun _ => True) init (by simp [init]) hlen ?_ ?_
    · simpa only [decide_true, List.filter_true, heq] using hfirst
    · rw [← hival]
      exact hinit i
  let secondList := keys.filter (fun x => first < x)
  let other := if i = zero then one else zero
  have hother : other ≠ i := by
    unfold other
    split
    · rename_i eq
      rw [eq]
      intro h
      have hval := congrArg Fin.val h
      change (1 : ℕ) = 0 at hval
      cases hval
    · rename_i ne
      exact Ne.symm ne
  have hlarge : first < keyVal other := by
    refine lt_of_le_of_ne ((List.min?_eq_some_iff.mp hfirst).2 _ (hmem other)) ?_
    rw [← hival]
    exact fun eq => hother ((scoreKey_injective m s eq).symm)
  have hnempty : secondList ≠ [] := List.ne_nil_of_mem
    (List.mem_filter.mpr ⟨hmem other, decide_eq_true hlarge⟩)
  obtain ⟨second, hsecond⟩ := Option.isSome_iff_exists.mp
    (show secondList.min?.isSome by
      rw [List.isSome_min?_iff]
      exact hnempty)
  obtain ⟨j, _, hjval⟩ := List.mem_map.mp (List.mem_filter.mp (List.min?_mem hsecond)).1
  have hsecondRead :
      Nat.fromBitsLE (binaryKeyScan width d key (fun j => first < Nat.fromBitsLE (key j)) init) =
        second := by
    refine binaryKeyScan_eq_min key (fun j => first < Nat.fromBitsLE (key j)) init
      (by simp [init]) hlen ?_ ?_
    · simpa only [secondList, keys, List.filter_map, Function.comp_def, heq] using hsecond
    · rw [← hjval]
      exact hinit j
  unfold targetScoreScanWords targetScoreScans
  constructor
  · change ((Nat.fromBitsLE (binaryKeyScan width d key (fun _ => True) init) % d).bits =
        (keys.min?.getD 0 % d).bits)
    simp only [hfirst, hfirstRead, Option.getD_some]
  · change (Nat.fromBitsLE (binaryKeyScan width d key (fun j =>
        Nat.fromBitsLE (binaryKeyScan width d key (fun _ => True) init) <
          Nat.fromBitsLE (key j)) init) / d -
        Nat.fromBitsLE (binaryKeyScan width d key (fun _ => True) init) / d).bits =
      ((keys.filter fun x => keys.min?.getD 0 < x).min?.getD 0 / d -
        keys.min?.getD 0 / d).bits
    rw [hfirstRead, hfirst, Option.getD_some, hsecondRead]
    change (second / d - first / d).bits = (secondList.min?.getD 0 / d - first / d).bits
    rw [hsecond, Option.getD_some]

end Sandwich
