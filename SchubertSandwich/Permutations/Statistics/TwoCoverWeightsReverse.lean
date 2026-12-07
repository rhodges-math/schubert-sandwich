import SchubertSandwich.Permutations.Statistics.TwoCoverWeightsPaths

/-! # Reversing two-step Bruhat intervals

Complementing permutation values reverses upward covers. Reversing the path at a fixed
endpoint carries the second cyclic orientation to the first orientation.
-/

namespace Schubert.FinPermutation

open Equiv Equiv.Perm

/-- Reversing a two-swap endpoint and complementing values reverses its two edges. -/
theorem twoSwap_reverse_endpoint {n : ℕ} (u w : Perm (Fin n)) (e f : Fin n × Fin n)
    (hw : w = (u * swap e.1 e.2) * swap f.1 f.2) :
    u.trans Fin.revPerm = (w.trans Fin.revPerm * swap f.1 f.2) * swap e.1 e.2 := by
  have hlast : w.trans Fin.revPerm * swap f.1 f.2 =
      (u * swap e.1 e.2).trans Fin.revPerm := by
    change (Fin.revPerm * w) * swap f.1 f.2 = Fin.revPerm * (u * swap e.1 e.2)
    rw [hw, mul_assoc, Equiv.mul_swap_mul_self]
  rw [hlast]
  change Fin.revPerm * u = (Fin.revPerm * (u * swap e.1 e.2)) * swap e.1 e.2
  rw [mul_assoc, Equiv.mul_swap_mul_self]

/-- Value complementation reverses an increasing two-step path between fixed endpoints. -/
theorem twoUpward_reverse_iff {n : ℕ} (u w : Perm (Fin n)) (e f : Fin n × Fin n)
    (hw : w = (u * swap e.1 e.2) * swap f.1 f.2) :
    (UpwardSwap u e ∧ UpwardSwap (u * swap e.1 e.2) f) ↔
      (UpwardSwap (w.trans Fin.revPerm) f ∧
        UpwardSwap (w.trans Fin.revPerm * swap f.1 f.2) e) := by
  have hlast : w.trans Fin.revPerm * swap f.1 f.2 =
      (u * swap e.1 e.2).trans Fin.revPerm := by
    change (Fin.revPerm * w) * swap f.1 f.2 = Fin.revPerm * (u * swap e.1 e.2)
    rw [hw, mul_assoc, Equiv.mul_swap_mul_self]
  have hprev := (twoSwap_reverse_endpoint u w e f hw).symm
  have hcu := length_trans_revPerm_add u
  have hcm := length_trans_revPerm_add (u * swap e.1 e.2)
  have hcw := length_trans_revPerm_add w
  have hlw := congrArg length hw
  have hllast := congrArg length hlast
  have hlprev := congrArg length hprev
  constructor
  · rintro ⟨⟨he, hfirst⟩, ⟨hf, hsecond⟩⟩
    exact ⟨⟨hf, by omega⟩, ⟨he, by omega⟩⟩
  · rintro ⟨⟨hf, hsecond⟩, ⟨he, hfirst⟩⟩
    exact ⟨⟨he, by omega⟩, ⟨hf, by omega⟩⟩

/-- The reverse middle endpoint equals its common-left factorization. -/
theorem twoSwap_reverse_left {n : ℕ} (u : Perm (Fin n)) (a b c : Fin n)
    (hab : a < b) (hbc : b < c) :
    (u * swap b c) * swap a b = (u * swap a b) * swap a c := by
  have h : swap b c * swap a b = swap a b * swap a c := by
    simpa only [mul_inv_rev, swap_inv] using
      congrArg Inv.inv (twoSwap_triple_left_eq a b c hab hbc)
  simpa only [mul_assoc] using congrArg (fun T : Perm (Fin n) => u * T) h

/-- The reverse middle endpoint equals its common-right factorization. -/
theorem twoSwap_reverse_right {n : ℕ} (u : Perm (Fin n)) (a b c : Fin n)
    (hab : a < b) (hbc : b < c) :
    (u * swap b c) * swap a b = (u * swap a c) * swap b c := by
  have h : swap b c * swap a b = swap a c * swap b c := by
    simpa only [mul_inv_rev, swap_inv] using
      congrArg Inv.inv (twoSwap_triple_right_eq a b c hab hbc)
  simpa only [mul_assoc] using congrArg (fun T : Perm (Fin n) => u * T) h

/-- Complementing values reverses an increasing two-step path at its fixed endpoint. -/
theorem TwoCoverPath.reverse {n : ℕ} {u w : Perm (Fin n)} {e f : Fin n × Fin n}
    (h : TwoCoverPath u w e f) :
    TwoCoverPath (w.trans Fin.revPerm) (u.trans Fin.revPerm) f e := by
  have hs := (twoUpward_reverse_iff u w e f h.2.2).mp ⟨h.1, h.2.1⟩
  exact ⟨hs.1, hs.2, twoSwap_reverse_endpoint u w e f h.2.2⟩

/-- Reversing and value-complementing a two-step path is an involutive correspondence. -/
theorem twoCoverPath_reverse_iff {n : ℕ} (u w : Perm (Fin n)) (e f : Fin n × Fin n) :
    TwoCoverPath u w e f ↔ TwoCoverPath (w.trans Fin.revPerm) (u.trans Fin.revPerm) f e := by
  have hrev (x : Perm (Fin n)) : (x.trans Fin.revPerm).trans Fin.revPerm = x := by
    apply Equiv.ext
    intro i
    change (x i).rev.rev = x i
    exact Fin.rev_rev (x i)
  exact ⟨TwoCoverPath.reverse, fun h => by simpa only [hrev] using h.reverse⟩

/-- Path reversal preserves both cut crossings and the distinct-left-endpoint column condition. -/
theorem columnPieriStep_reverse_iff {n : ℕ} (cut : Fin (n - 1)) (u w : Perm (Fin n)) :
    ColumnPieriStep cut u w ↔ ColumnPieriStep cut (w.trans Fin.revPerm) (u.trans Fin.revPerm) := by
  rw [columnPieriStep_iff_path, columnPieriStep_iff_path]
  constructor
  · rintro ⟨e, f, hp, hce, hcf, hne⟩
    exact ⟨f, e, hp.reverse, hcf, hce, hne.symm⟩
  · rintro ⟨e, f, hp, hce, hcf, hne⟩
    exact ⟨f, e, (twoCoverPath_reverse_iff u w f e).mpr hp, hcf, hce, hne.symm⟩

end Schubert.FinPermutation
