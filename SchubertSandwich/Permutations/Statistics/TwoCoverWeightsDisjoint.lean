import SchubertSandwich.Permutations.Statistics.TwoCoverWeightsCommuting
import SchubertSandwich.Permutations.Statistics.TwoCoverWeightsSums

/-! # The weighted identity on disjoint roots

An increasing disjoint pair gives exactly its two commuting paths. Both are column
crossings exactly when both cut indicators equal one, and each path has their product weight.
-/

namespace Schubert.FinPermutation

open Equiv Equiv.Perm
open scoped BigOperators

/-- Disjoint increasing roots give exactly the two commuting paths to their endpoint. -/
theorem twoCoverPath_disjoint_iff {n : ℕ} (u : Perm (Fin n)) (e f : Fin n × Fin n)
    (he : UpwardSwap u e) (hf : UpwardSwap (u * swap e.1 e.2) f)
    (h11 : e.1 ≠ f.1) (h12 : e.1 ≠ f.2) (h21 : e.2 ≠ f.1) (h22 : e.2 ≠ f.2)
    (p q : Fin n × Fin n) :
    TwoCoverPath u ((u * swap e.1 e.2) * swap f.1 f.2) p q ↔
      (p = e ∧ q = f) ∨ (p = f ∧ q = e) := by
  constructor
  · intro h
    have hprod : swap p.1 p.2 * swap q.1 q.2 = swap e.1 e.2 * swap f.1 f.2 := by
      apply mul_left_cancel (a := u)
      simpa only [mul_assoc] using h.2.2.symm
    exact twoSwap_disjoint_factors e f p q he.1 hf.1 h.1.1 h.2.1.1
      h11 h12 h21 h22 hprod
  · rintro (⟨hp, hq⟩ | ⟨hp, hq⟩)
    · subst p
      subst q
      exact ⟨he, hf, rfl⟩
    · subst p
      subst q
      have hs := upward_disjoint_commute u e f he hf h11 h12 h21 h22
      refine ⟨hs.1, hs.2, ?_⟩
      have hcomm : swap e.1 e.2 * swap f.1 f.2 = swap f.1 f.2 * swap e.1 e.2 := by
        apply (disjoint_swap_swap ?_).commute.eq
        simp_all [List.nodup_cons, he.1.ne, hf.1.ne]
      simpa only [mul_assoc] using congrArg (fun T : Perm (Fin n) => u * T) hcomm

/-- A disjoint-root endpoint is a column crossing exactly when both roots cross the cut. -/
theorem columnPieriStep_disjoint_iff {n : ℕ} (cut : Fin (n - 1)) (u : Perm (Fin n))
    (e f : Fin n × Fin n) (he : UpwardSwap u e) (hf : UpwardSwap (u * swap e.1 e.2) f)
    (h11 : e.1 ≠ f.1) (h12 : e.1 ≠ f.2) (h21 : e.2 ≠ f.1) (h22 : e.2 ≠ f.2) :
    ColumnPieriStep cut u ((u * swap e.1 e.2) * swap f.1 f.2) ↔
      crossingEntry cut e = 1 ∧ crossingEntry cut f = 1 := by
  constructor
  · intro h
    obtain ⟨p, q, hp, hcp, hcq, _⟩ := (columnPieriStep_iff_path cut u _).mp h
    rcases (twoCoverPath_disjoint_iff u e f he hf h11 h12 h21 h22 p q).mp hp with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hcp, hcq⟩
    · exact ⟨hcq, hcp⟩
  · rintro ⟨hce, hcf⟩
    exact ⟨e, f, (monkStep_iff_upward_crossing cut u e).mpr ⟨he, hce⟩,
      (monkStep_iff_upward_crossing cut (u * swap e.1 e.2) f).mpr ⟨hf, hcf⟩, h11, rfl⟩

/-- The complete cut-weight sum on disjoint roots counts a column crossing twice. -/
theorem twoCover_sum_disjoint {n : ℕ} (cut : Fin (n - 1)) (u : Perm (Fin n))
    (e f : Fin n × Fin n) (he : UpwardSwap u e) (hf : UpwardSwap (u * swap e.1 e.2) f)
    (h11 : e.1 ≠ f.1) (h12 : e.1 ≠ f.2) (h21 : e.2 ≠ f.1) (h22 : e.2 ≠ f.2) :
    (∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
      if TwoCoverPath u ((u * swap e.1 e.2) * swap f.1 f.2) p q
        then twoCoverWeight cut p q else 0) =
      if ColumnPieriStep cut u ((u * swap e.1 e.2) * swap f.1 f.2) then 2 else 0 := by
  have hA : TwoCoverPath u ((u * swap e.1 e.2) * swap f.1 f.2) e f := ⟨he, hf, rfl⟩
  have hB : TwoCoverPath u ((u * swap e.1 e.2) * swap f.1 f.2) f e :=
    (twoCoverPath_disjoint_iff u e f he hf h11 h12 h21 h22 f e).mpr (Or.inr ⟨rfl, rfl⟩)
  have hne : (e, f) ≠ (f, e) :=
    fun h => h11 (congrArg (fun ef : (Fin n × Fin n) × (Fin n × Fin n) => ef.1.1) h)
  have hall (p q : Fin n × Fin n)
      (h : TwoCoverPath u ((u * swap e.1 e.2) * swap f.1 f.2) p q) :
      (p, q) = (e, f) ∨ (p, q) = (f, e) := by
    rcases (twoCoverPath_disjoint_iff u e f he hf h11 h12 h21 h22 p q).mp h with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [twoCover_sum_of_two cut u _ _ _ hne hA hB hall,
    twoCoverWeight_comm cut f e, twoCoverWeight_disjoint cut e f h11 h12 h21 h22]
  simp only [columnPieriStep_disjoint_iff cut u e f he hf h11 h12 h21 h22]
  unfold crossingEntry
  split_ifs <;> norm_num at *

end Schubert.FinPermutation
