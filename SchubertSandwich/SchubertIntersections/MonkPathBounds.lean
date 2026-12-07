import SchubertSandwich.SchubertIntersections.MonkPathExpansion
import Mathlib.Data.Nat.Choose.Basic

/-! # A length bound for coefficients from ordered crossing chains

The adjacent steps of a reduced expression give one crossing chain from the
identity. Multiplying the expansion by another basis class preserves its
contribution since all coefficients count flags. Every possible chain is
specified by a sequence of increasing pairs.
-/

noncomputable section

namespace SchubertIntersections

open Schubert.FinPermutation
open scoped BigOperators Classical

private theorem reducedWord_has_monkChain {n m : ℕ} (cuts : Fin m → Fin (n - 1))
    (hred : (applyRightAdjacentWord (List.ofFn fun i => adjacentPositionOfIndex (cuts i))
      (Equiv.refl (Fin n))).length = m) :
    Nonempty {edges : Fin m → Fin n × Fin n // MonkChain cuts 1
      (applyRightAdjacentWord (List.ofFn fun i => adjacentPositionOfIndex (cuts i))
        (Equiv.refl (Fin n))) edges} := by
  induction m with
  | zero =>
      let edges : Fin 0 → Fin n × Fin n := Fin.elim0
      exact ⟨⟨edges, (monkChain_zero_iff _ _ _ edges).mpr rfl⟩⟩
  | succ m ih =>
      let earlier := Fin.init cuts
      let cut := cuts (Fin.last m)
      let a := adjacentPositionOfIndex cut
      let word := List.ofFn fun i => adjacentPositionOfIndex (earlier i)
      have hword : List.ofFn (fun i => adjacentPositionOfIndex (cuts i)) = word ++ [a] := by
        rw [List.ofFn_succ_last]
        rfl
      rw [hword] at hred ⊢
      have hlength : word.length = m := List.length_ofFn
      obtain ⟨hpre, hstep⟩ := reduced_append_prefix_and_ascent word a (by
        rw [List.length_append, List.length_singleton, hlength]
        exact hred)
      obtain ⟨⟨edges, hchain⟩⟩ := ih earlier (hpre.trans hlength)
      let v := applyRightAdjacentWord word (Equiv.refl (Fin n))
      let target := applyRightAdjacentWord (word ++ [a]) (Equiv.refl (Fin n))
      have htarget : target = v * Equiv.swap a.left a.right := by
        simp only [target, v, applyRightAdjacentWord_append, applyRightAdjacentWord_cons,
          applyRightAdjacentWord_nil]
        rfl
      have hs : MonkStep cut v (a.left, a.right) :=
        ⟨a.left_lt_right, le_rfl, Nat.lt_succ_self cut.val,
          (length_rightAdjacentSwap_of_ascent v a hstep).symm⟩
      have hcuts : Fin.snoc earlier cut = cuts :=
        Fin.snoc_init_self (α := fun _ : Fin (m + 1) => Fin (n - 1)) cuts
      refine ⟨⟨Fin.snoc edges (a.left, a.right), ?_⟩⟩
      change MonkChain cuts 1 target (Fin.snoc edges (a.left, a.right))
      rw [← hcuts]
      apply (monkChain_snoc_iff cut earlier 1 target (a.left, a.right) edges).mpr
      change MonkChain earlier 1 (monkPathVertex 1 edges m) edges ∧
        MonkStep cut (monkPathVertex 1 edges m) (a.left, a.right) ∧
        target = monkPathVertex 1 edges m * Equiv.swap a.left a.right
      rw [hchain.1]
      exact ⟨hchain, hs, htarget⟩

/-- The canonical reduced word gives a chain with its own cuts and endpoint. -/
theorem one_le_monkChainCount_reduced {n : ℕ} (u : Equiv.Perm (Fin n)) :
    1 ≤ monkChainCount (canonicalReducedWord u).get 1 u := by
  have h := reducedWord_has_monkChain (canonicalReducedWord u).get
    (canonicalReducedWord_ofFn_reduced u)
  rw [canonicalReducedWord_ofFn_product u] at h
  exact Nat.card_pos_iff.mpr ⟨h, inferInstance⟩

/-- Each edge of a crossing chain is an increasing pair of positions of its rank. -/
theorem monkChainCount_le_choose_pow {n m : ℕ} (cuts : Fin m → Fin (n - 1))
    (u w : Equiv.Perm (Fin n)) : monkChainCount cuts u w ≤ (n.choose 2) ^ m := by
  let Pair := {edge : Fin n × Fin n // edge.1 < edge.2}
  let f : {edges : Fin m → Fin n × Fin n // MonkChain cuts u w edges} → Fin m → Pair :=
    fun chain j => ⟨chain.val j, (chain.prop.2 j).1⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext j
    exact congrArg (fun z => (z j).val) h
  have hpair : Fintype.card Pair = n.choose 2 := by
    have heq : Fintype.card Pair = (increasingPairs n).card :=
      Fintype.card_of_subtype _ (fun x => by simp [increasingPairs])
    rw [heq, Nat.choose_two_right, ← length_revPerm_eq_half, length,
      inversionSet_revPerm]
  exact (Nat.card_le_card_of_injective f hf).trans_eq (by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, hpair])

/-- The contribution of the reduced-word chain bounds the intersection coefficient. -/
theorem schubertCoefficient_le_monkPath_bound {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    schubertCoefficient u v w ≤ (n.choose 2) ^ length u := by
  let cuts := (canonicalReducedWord u).get
  calc
    schubertCoefficient u v w ≤ monkChainCount cuts 1 u * schubertCoefficient u v w := by
      simpa only [one_mul] using Nat.mul_le_mul_right (schubertCoefficient u v w)
        (one_le_monkChainCount_reduced u)
    _ ≤ ∑ x : Equiv.Perm (Fin n), monkChainCount cuts 1 x * schubertCoefficient x v w :=
      Finset.single_le_sum
        (f := fun x => monkChainCount cuts 1 x * schubertCoefficient x v w)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
    _ = monkChainCount cuts v w := monkChainCount_expansion cuts v w
    _ ≤ (n.choose 2) ^ length u := by
      rw [← canonicalReducedWord_length u]
      exact monkChainCount_le_choose_pow cuts v w

end SchubertIntersections
