import SchubertSandwich.Paper.PieriBlockPatterns
import Mathlib.Data.Finset.Dedup

/-! # Products built from the observed column rotations -/

noncomputable section

namespace Sandwich

open scoped Classical

private def PieriBlock {n : ℕ} (k : Fin (n - 2)) (x : Fin n) : Prop :=
  k.val ≤ x.val ∧ x.val < k.val + 3

private def SeparatedStarts {n : ℕ} (a b : Fin (n - 2)) : Prop :=
  a.val + 3 ≤ b.val ∨ b.val + 3 ≤ a.val

private theorem pairFactor_fixes {n : ℕ} {a : Fin (n - 2)} {x : Fin n} (h : ¬PieriBlock a x) :
    pieriPairFactor a x = x :=
  by_contra fun he => h ((pieriPair_moves_iff a x).mp he)

private theorem pairFactor_block {n : ℕ} {a : Fin (n - 2)} {x : Fin n}
    (h : PieriBlock a x) : PieriBlock a (pieriPairFactor a x) := by
  unfold PieriBlock at h ⊢
  rw [pieriPairFactor_val]
  split_ifs <;> omega

private theorem block_disjoint {n : ℕ} {a b : Fin (n - 2)} {x : Fin n}
    (h : SeparatedStarts a b) (hx : PieriBlock a x) : ¬PieriBlock b x := by
  unfold PieriBlock SeparatedStarts at *
  omega

private theorem pieriProduct_fixed {n : ℕ} (starts : List (Fin (n - 2))) (x : Fin n)
    (h : ∀ k ∈ starts, ¬PieriBlock k x) :
    (starts.map pieriPairFactor).prod x = x := by
  induction starts with
  | nil => simp
  | cons a rest ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
      ih (fun k hk => h k (List.mem_cons_of_mem _ hk)),
      pairFactor_fixes (h a (List.mem_cons_self ..))]

private theorem pieriProduct_agrees {n : ℕ} (starts : List (Fin (n - 2)))
    (hs : starts.Pairwise SeparatedStarts)
    {k : Fin (n - 2)} (hk : k ∈ starts) (x : Fin n) (hx : PieriBlock k x) :
    (starts.map pieriPairFactor).prod x = pieriPairFactor k x := by
  induction starts with
  | nil => simp at hk
  | cons a rest ih =>
    have hp := List.pairwise_cons.mp hs
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    rcases List.mem_cons.mp hk with rfl | hk
    · rw [pieriProduct_fixed rest x (fun j hj => block_disjoint (hp.1 j hj) hx)]
    · rw [ih hp.2 hk]
      have ha := hp.1 k hk
      exact pairFactor_fixes (block_disjoint (Or.symm ha) (pairFactor_block hx))

private theorem pieriBlockPosition_mem {n : ℕ} (k : Fin (n - 2)) (j : Fin 3) :
    PieriBlock k (pieriBlockPosition k j) := by
  change k.val ≤ k.val + j.val ∧ k.val + j.val < k.val + 3
  have := j.isLt
  omega

/-- A separated column product is exactly the permutation covered by its fixed points and local
three-position rotations. -/
theorem separatedPieriProduct_iff_local {n : ℕ} (v : Equiv.Perm (Fin n)) :
    IsSeparatedPieriProduct v ↔ ∀ i : Fin n, v i = i ∨
      ∃ k : Fin (n - 2), IsPieriBlockPattern v k ∧ k.val ≤ i.val ∧ i.val < k.val + 3 := by
  constructor
  · rintro ⟨starts, hp, rfl⟩ i
    by_cases uncovered : ∃ k ∈ starts, PieriBlock k i
    · obtain ⟨k, hk, hi⟩ := uncovered
      refine Or.inr ⟨k, ?_, hi⟩
      unfold IsPieriBlockPattern
      rw [pieriProduct_agrees starts hp hk _ (pieriBlockPosition_mem k 0),
        pieriProduct_agrees starts hp hk _ (pieriBlockPosition_mem k 1),
        pieriProduct_agrees starts hp hk _ (pieriBlockPosition_mem k 2)]
      have h₀ : (pieriBlockPosition k 0).val = k.val := rfl
      have h₁ : (pieriBlockPosition k 1).val = k.val + 1 := rfl
      have h₂ : (pieriBlockPosition k 2).val = k.val + 2 := rfl
      simp only [pieriPairFactor_val, h₀, h₁, h₂]
      split_ifs <;> omega
    · exact Or.inl (pieriProduct_fixed starts i (fun j hj h => uncovered ⟨j, hj, h⟩))
  · intro hc
    let S := (Finset.univ : Finset (Fin (n - 2))).filter (IsPieriBlockPattern v)
    let starts := S.toList
    have hmem (k : Fin (n - 2)) : k ∈ starts ↔ IsPieriBlockPattern v k := by simp [starts, S]
    have hp : starts.Pairwise SeparatedStarts := by
      apply (S.nodup_toList).imp_of_mem
      intro a b ha hb hne
      have hv : a.val ≠ b.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hv with hab | hba
      · exact Or.inl (pieriBlockPatterns_separated v ((hmem a).mp ha) ((hmem b).mp hb) hab)
      · exact Or.inr (pieriBlockPatterns_separated v ((hmem b).mp hb) ((hmem a).mp ha) hba)
    refine ⟨starts, hp, ?_⟩
    apply Equiv.ext
    intro i
    rcases hc i with hi | ⟨k, hk, hblock⟩
    · rw [hi, pieriProduct_fixed starts i]
      intro j hj hm
      exact (pieriPair_moves_iff j i).mpr hm
        ((pieriBlockPattern_apply v j ((hmem j).mp hj) i hm).trans hi)
    · rw [pieriProduct_agrees starts hp ((hmem k).mpr hk) i hblock,
        pieriBlockPattern_apply v k hk i hblock]

end Sandwich
