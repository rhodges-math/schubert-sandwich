import SchubertSandwich.SchubertIntersections.OppositeCellTransport
import SchubertSandwich.SchubertIntersections.RankInvariants
import SchubertSandwich.FlagVarieties.TypeA.Permutations.BruhatGraded

/-! # Relative ranks for two opposite reference flags -/

noncomputable section

namespace SchubertIntersections

open FlagVarieties FlagVarieties.Foundations Schubert.FinPermutation

private theorem reverse_rank_add_rank {n : ℕ} (u : Equiv.Perm (Fin n))
    (p q : Fin n) (hq : 0 < q.val) :
    bruhatRank (u.trans Fin.revPerm) p ⟨n - q.val, by have := q.isLt; omega⟩ +
      bruhatRank u p q = p.val + 1 := by
  let positions := (Finset.univ : Finset (Fin n)).filter fun i => i ≤ p
  have hpref : positions.card = p.val + 1 := by
    simp only [positions, Fin.le_def, ← Nat.lt_succ_iff]
    rw [Fin.card_filter_val_lt, Nat.min_eq_right (Nat.succ_le_of_lt p.isLt)]
  have hfirst : bruhatRank (u.trans Fin.revPerm) p
      ⟨n - q.val, by have := q.isLt; omega⟩ =
      (positions.filter fun i => ¬ q ≤ u i).card := by
    unfold bruhatRank
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, positions]
    apply and_congr_right
    intro _
    change n - q.val ≤ (u i).rev.val ↔ ¬ q.val ≤ (u i).val
    rw [Fin.val_rev]
    have hi := (u i).isLt
    have hq' := q.isLt
    omega
  have hsecond : bruhatRank u p q = (positions.filter fun i => q ≤ u i).card := by
    unfold bruhatRank
    rw [Finset.filter_filter]
  rw [hfirst, hsecond, add_comm, Finset.card_filter_add_card_filter_not]
  exact hpref

private theorem basis_reversal {n : ℕ} (i : Fin n) :
    Matrix.toLin' (permMatrix (A := ℂ) n Fin.revPerm) (Pi.basisFun ℂ (Fin n) i) =
      Pi.basisFun ℂ (Fin n) (Fin.revPerm i) := by
  funext j
  rw [permMatrix_toLin_apply]
  simp only [Pi.basisFun_apply, Fin.revPerm_symm, Fin.revPerm_apply, Pi.single_apply]
  exact if_congr Fin.rev_eq_iff rfl rfl

private theorem initial_span_map_rev {n q : ℕ} (hq : q ≤ n) :
    (stdSpan ℂ n (n - q)).map (Matrix.toLin' (permMatrix n Fin.revPerm)) = stdTail ℂ n q := by
  unfold stdSpan stdTail
  rw [Submodule.map_span, Set.image_image]
  have hmap : (Matrix.toLin' (permMatrix (A := ℂ) n Fin.revPerm)) ∘ Pi.basisFun ℂ (Fin n) =
      (Pi.basisFun ℂ (Fin n)) ∘ Fin.revPerm := by
    funext i
    exact basis_reversal i
  change Submodule.span ℂ (((Matrix.toLin' (permMatrix n Fin.revPerm)) ∘
    Pi.basisFun ℂ (Fin n)) '' {i | i.val < n - q}) = _
  have hpreimage :
      (Fin.revPerm : Equiv.Perm (Fin n)) '' {i : Fin n | i.val < n - q} =
        {i : Fin n | q ≤ i.val} := by
    ext j
    constructor
    · rintro ⟨i, hi, rfl⟩
      change i.val < n - q at hi
      change q ≤ i.rev.val
      rw [Fin.val_rev]
      omega
    · intro hj
      refine ⟨j.rev, ?_, Fin.rev_rev _⟩
      change q ≤ j.val at hj
      change j.rev.val < n - q
      rw [Fin.val_rev]
      have hi := j.isLt
      omega
  rw [hmap]
  change Submodule.span ℂ ((fun i : Fin n => Pi.basisFun ℂ (Fin n) (Fin.revPerm i)) ''
    {i : Fin n | i.val < n - q}) = _
  rw [← Set.image_image (Pi.basisFun ℂ (Fin n)) (Fin.revPerm : Fin n → Fin n), hpreimage]

/-- A flag in the ordinary cell of w₀u and the reversed cell of w forces u ≤ w. -/
theorem bruhatLE_of_opposite_cell_flags {n : ℕ} {u w : Equiv.Perm (Fin n)}
    (x : CellIndex (u.trans Fin.revPerm) → ℂ) (y : CellIndex w → ℂ)
    (h : cellFlag (u.trans Fin.revPerm) x =
      flagTransport n (permMatrixUnit Fin.revPerm, cellFlag w y)) : u ≤ᴮ w := by
  intro p q
  by_cases hq : q.val = 0
  · unfold bruhatRank
    have hle (v : Equiv.Perm (Fin n)) (i : Fin n) : q ≤ v i := by
      change q.val ≤ (v i).val
      omega
    simp only [hle, and_true, le_refl]
  have hqpos : 0 < q.val := by omega
  let k : Fin n := ⟨n - q.val, by have := q.isLt; omega⟩
  let P := cellFlag (u.trans Fin.revPerm) x
  let V := (P.step p.succ).toSubmodule
  let A := stdSpan ℂ n k.val
  let B := stdTail ℂ n k.val
  let J := permMatrixUnit (R := ℂ) (Fin.revPerm : Equiv.Perm (Fin n))
  let j := J.val.toLinearEquiv' J.isUnit.invertible
  have hA : Module.finrank ℂ ↥(V ⊔ A) = k.val + bruhatRank (u.trans Fin.revPerm) p k :=
    cellFlag_sum_finrank _ x p k
  have hV : V = ((cellFlag w y).step p.succ).toSubmodule.map j.toLinearMap := by
    change (P.step p.succ).toSubmodule = _
    change P = flagTransport n (J, cellFlag w y) at h
    rw [h]
    rfl
  have hB : B = (stdSpan ℂ n q.val).map j.toLinearMap := by
    have he : n - k.val = q.val := by
      change n - (n - q.val) = q.val
      have := q.isLt
      omega
    have hm := initial_span_map_rev (Nat.le_of_lt k.isLt)
    rw [he] at hm
    exact hm.symm
  have hBdim : Module.finrank ℂ ↥(V ⊔ B) = q.val + bruhatRank w p q := by
    rw [hV, hB, ← Submodule.map_sup, j.finrank_map_eq]
    exact cellFlag_sum_finrank w y p q
  have hs : (V ⊔ A) ⊔ (V ⊔ B) = ⊤ := by
    rw [sup_sup_sup_comm, sup_idem, (isCompl_stdSpan_stdTail (A := ℂ) (n := n) k.val).sup_eq_top,
      sup_top_eq]
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (V ⊔ A) (V ⊔ B)
  have hambient : Module.finrank ℂ (Fin n → ℂ) = n := by simp
  rw [hs, hA, hBdim, finrank_top, hambient] at hr
  have hdim : Module.finrank ℂ V = p.val + 1 :=
    FieldFlags.step_finrank (RingFlag.toFieldFlag P) p.succ
  have hle := Submodule.finrank_mono
    (show V ≤ (V ⊔ A) ⊓ (V ⊔ B) from le_inf le_sup_left le_sup_left)
  rw [hdim] at hle
  have hrev := reverse_rank_add_rank u p q hqpos
  change bruhatRank (u.trans Fin.revPerm) p k + bruhatRank u p q = p.val + 1 at hrev
  have hk : k.val + q.val = n := by
    change n - q.val + q.val = n
    have := q.isLt
    omega
  omega

end SchubertIntersections
