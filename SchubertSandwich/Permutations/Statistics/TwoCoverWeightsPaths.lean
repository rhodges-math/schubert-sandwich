import SchubertSandwich.Permutations.Statistics.TwoCoverWeightsTriple
import SchubertSandwich.Permutations.Statistics.TwoCoverWeightsDiamondBack

/-! # Increasing paths and column crossings on a three-cycle

A fixed three-position endpoint has its middle path and exactly one other path.
Cut crossing and different left endpoints then select precisely the common-right path.
-/

namespace Schubert.FinPermutation

open Equiv Equiv.Perm

/-- An increasing two-transposition path between prescribed endpoints. -/
def TwoCoverPath {n : ℕ} (u w : Perm (Fin n)) (e f : Fin n × Fin n) : Prop :=
  UpwardSwap u e ∧ UpwardSwap (u * swap e.1 e.2) f ∧
    w = (u * swap e.1 e.2) * swap f.1 f.2

/-- The finite cover tests and endpoint equality decide a two-step path. -/
instance twoCoverPathDecidable {n : ℕ} (u w : Perm (Fin n)) (e f : Fin n × Fin n) :
    Decidable (TwoCoverPath u w e f) := by
  unfold TwoCoverPath
  infer_instance

/-- Column steps are increasing two-step paths with both crossings and distinct left endpoints. -/
theorem columnPieriStep_iff_path {n : ℕ} (cut : Fin (n - 1)) (u w : Perm (Fin n)) :
    ColumnPieriStep cut u w ↔ ∃ e f : Fin n × Fin n,
      TwoCoverPath u w e f ∧ crossingEntry cut e = 1 ∧ crossingEntry cut f = 1 ∧ e.1 ≠ f.1 := by
  constructor
  · rintro ⟨e, f, he, hf, hne, hend⟩
    obtain ⟨hue, hce⟩ := (monkStep_iff_upward_crossing cut u e).mp he
    obtain ⟨huf, hcf⟩ := (monkStep_iff_upward_crossing cut (u * swap e.1 e.2) f).mp hf
    exact ⟨e, f, ⟨hue, huf, hend⟩, hce, hcf, hne⟩
  · rintro ⟨e, f, hp, hce, hcf, hne⟩
    exact ⟨e, f, (monkStep_iff_upward_crossing cut u e).mpr ⟨hp.1, hce⟩,
      (monkStep_iff_upward_crossing cut (u * swap e.1 e.2) f).mpr ⟨hp.2.1, hcf⟩,
      hne, hp.2.2⟩

/-- The common-left interval has exactly the middle and common-left increasing paths. -/
theorem twoCoverPath_left_iff {n : ℕ} (u : Perm (Fin n)) (a b c : Fin n)
    (hab : a < b) (hbc : b < c)
    (hleft : UpwardSwap u (a, c) ∧ UpwardSwap (u * swap a c) (a, b))
    (e f : Fin n × Fin n) :
    TwoCoverPath u ((u * swap a b) * swap b c) e f ↔
      (e = (a, b) ∧ f = (b, c)) ∨ (e = (a, c) ∧ f = (a, b)) := by
  constructor
  · intro h
    have hprod : swap e.1 e.2 * swap f.1 f.2 = swap a b * swap b c := by
      apply mul_left_cancel (a := u)
      simpa only [mul_assoc] using h.2.2.symm
    rcases twoSwap_triple_factors a b c e f hab hbc h.1.1 h.2.1.1 hprod with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (upward_diamond_exclusive u a b c hab hbc hleft ⟨h.1, h.2.1⟩).elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have hmid := upward_middle_of_left u a b c hab hbc hleft.1 hleft.2
      exact ⟨hmid.1, hmid.2, rfl⟩
    · refine ⟨hleft.1, hleft.2, ?_⟩
      simpa only [mul_assoc] using congrArg (fun T : Perm (Fin n) => u * T)
        (twoSwap_triple_left_eq a b c hab hbc)

/-- The common-right interval has exactly the middle and common-right increasing paths. -/
theorem twoCoverPath_right_iff {n : ℕ} (u : Perm (Fin n)) (a b c : Fin n)
    (hab : a < b) (hbc : b < c)
    (hright : UpwardSwap u (b, c) ∧ UpwardSwap (u * swap b c) (a, c))
    (e f : Fin n × Fin n) :
    TwoCoverPath u ((u * swap a b) * swap b c) e f ↔
      (e = (a, b) ∧ f = (b, c)) ∨ (e = (b, c) ∧ f = (a, c)) := by
  constructor
  · intro h
    have hprod : swap e.1 e.2 * swap f.1 f.2 = swap a b * swap b c := by
      apply mul_left_cancel (a := u)
      simpa only [mul_assoc] using h.2.2.symm
    rcases twoSwap_triple_factors a b c e f hab hbc h.1.1 h.2.1.1 hprod with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact (upward_diamond_exclusive u a b c hab hbc ⟨h.1, h.2.1⟩ hright).elim
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have hmid := upward_middle_of_right u a b c hab hbc hright.1 hright.2
      exact ⟨hmid.1, hmid.2, rfl⟩
    · refine ⟨hright.1, hright.2, ?_⟩
      simpa only [mul_assoc] using congrArg (fun T : Perm (Fin n) => u * T)
        (twoSwap_triple_right_eq a b c hab hbc)

/-- The common-left interval cannot contain a two-box column crossing. -/
theorem columnPieriStep_not_left {n : ℕ} (cut : Fin (n - 1)) (u : Perm (Fin n))
    (a b c : Fin n) (hab : a < b) (hbc : b < c)
    (hleft : UpwardSwap u (a, c) ∧ UpwardSwap (u * swap a c) (a, b)) :
    ¬ColumnPieriStep cut u ((u * swap a b) * swap b c) := by
  rintro ⟨e, f, he, hf, hne, hend⟩
  have hp : TwoCoverPath u ((u * swap a b) * swap b c) e f :=
    ⟨⟨he.1, he.2.2.2⟩, ⟨hf.1, hf.2.2.2⟩, hend⟩
  rcases (twoCoverPath_left_iff u a b c hab hbc hleft e f).mp hp with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 := he.2.2.1
    have h2 := hf.2.1
    change cut.val < b.val at h1
    change b.val ≤ cut.val at h2
    omega
  · exact hne rfl

/-- The common-right interval is a column step exactly when the upper two positions cross. -/
theorem columnPieriStep_right_iff {n : ℕ} (cut : Fin (n - 1)) (u : Perm (Fin n))
    (a b c : Fin n) (hab : a < b) (hbc : b < c)
    (hright : UpwardSwap u (b, c) ∧ UpwardSwap (u * swap b c) (a, c)) :
    ColumnPieriStep cut u ((u * swap a b) * swap b c) ↔
      b.val ≤ cut.val ∧ cut.val < c.val := by
  constructor
  · rintro ⟨e, f, he, hf, hne, hend⟩
    have hp : TwoCoverPath u ((u * swap a b) * swap b c) e f :=
      ⟨⟨he.1, he.2.2.2⟩, ⟨hf.1, hf.2.2.2⟩, hend⟩
    rcases (twoCoverPath_right_iff u a b c hab hbc hright e f).mp hp with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1 := he.2.2.1
      have h2 := hf.2.1
      change cut.val < b.val at h1
      change b.val ≤ cut.val at h2
      omega
    · exact ⟨he.2.1, he.2.2.1⟩
  · intro hcut
    have hca : a.val ≤ cut.val := Nat.le_trans (Nat.le_of_lt hab) hcut.1
    refine ⟨(b, c), (a, c), ⟨hbc, hcut.1, hcut.2, hright.1.2⟩,
      ⟨lt_trans hab hbc, hca, hcut.2, hright.2.2⟩, hab.ne.symm, ?_⟩
    simpa only [mul_assoc] using congrArg (fun T : Perm (Fin n) => u * T)
      (twoSwap_triple_right_eq a b c hab hbc)

end Schubert.FinPermutation
