import SchubertSandwich.SchubertPolynomials.Products.BlockSum
import SchubertSandwich.SchubertPolynomials.Coinvariants.QuotientBasis
import SchubertSandwich.FlagVarieties.TypeA.Permutations.ColumnPieri
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Pairwise

/-! # Schubert classes for factors on separated cuts -/

namespace SchubertPolynomial

open FinitaryPerm Schubert.FinPermutation

private theorem fixed_product {ι : Type*} {n : ℕ} (labels : List ι)
    (factor : ι → Equiv.Perm (Fin n)) (i : Fin n) (hf : ∀ a ∈ labels, factor a i = i) :
    (labels.map factor).prod i = i := by
  induction labels with
  | nil => rfl
  | cons a rest ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
      ih (fun b hb => hf b (List.mem_cons_of_mem _ hb)),
      hf a (List.mem_cons_self ..)]

private theorem ofFinite_fixes {n : ℕ} (w : Equiv.Perm (Fin n)) (j : ℕ+)
    (hf : ∀ i : Fin n, i.val + 1 = (j : ℕ) → w i = i) : ofFinite n w j = j := by
  by_cases hjn : (j : ℕ) ≤ n
  · let i := (positiveIndex n).symm ⟨j, hjn⟩
    have hj : (positiveIndex n i).val = j :=
      congrArg Subtype.val ((positiveIndex n).apply_symm_apply ⟨j, hjn⟩)
    have hi : i.val + 1 = (j : ℕ) := congrArg PNat.val hj
    rw [← hj, ofFinite_apply_position, hf i hi]
  · exact ofFinite_apply_above n w j (Nat.lt_of_not_ge hjn)

private theorem block_product {ι : Type*} {n : ℕ} (labels : List ι)
    (lo hi : ι → ℕ) (factor : ι → Equiv.Perm (Fin n))
    (hsep : labels.Pairwise (fun x y => hi x ≤ lo y))
    (hlo : ∀ a ∈ labels, ∀ i : Fin n, i.val < lo a → factor a i = i)
    (hhi : ∀ a ∈ labels, ∀ i : Fin n, hi a ≤ i.val → factor a i = i) :
    schubert ℤ (ofFinite n (labels.map factor).prod) =
      (labels.map (fun a => schubert ℤ (ofFinite n (factor a)))).prod := by
  induction labels using List.reverseRecOn with
  | nil => simp only [List.map_nil, List.prod_nil, ofFinite_one, schubert_one]
  | append_singleton labels a ih =>
    have ha : a ∈ labels ++ [a] := List.mem_append_right _ (List.mem_singleton_self _)
    have hl := List.pairwise_append.mp hsep
    have hleft : IsSupported (lo a) (ofFinite n (labels.map factor).prod) := by
      intro j hj
      apply ofFinite_fixes
      intro i hi'
      exact fixed_product labels factor i (fun b hb =>
        hhi b (List.mem_append_left _ hb) i ((hl.2.2 b hb a (List.mem_singleton_self _)).trans
          (by omega)))
    have hright (j : ℕ+) (hj : (j : ℕ) ≤ lo a) : ofFinite n (factor a) j = j := by
      apply ofFinite_fixes
      intro i hi'
      exact hlo a ha i (by omega)
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, ofFinite_mul,
      schubert_mul_of_disjoint_intervals ℤ (lo a) _ _ hleft hright,
      ih hl.1 (fun b hb => hlo b (List.mem_append_left _ hb))
        (fun b hb => hhi b (List.mem_append_left _ hb))]
    simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]

/-- The simple reflection or two-box column factor ending at a cut. -/
def cutFactor {n : ℕ} (r : ℕ) (cut : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  if r = 1 then adjacentTransposition (adjacentPositionOfIndex cut) else columnPieriFactor cut

private theorem cutFactor_fixes {n r : ℕ} (hr : r = 1 ∨ r = 2) (cut : Fin (n - 1))
    (hpos : r ≤ cut.val + 1) (i : Fin n)
    (hoff : i.val < cut.val + 1 - r ∨ cut.val + 2 ≤ i.val) : cutFactor r cut i = i := by
  rcases hr with rfl | rfl
  · have ha : i ≠ (adjacentPositionOfIndex cut).left := by
      intro h
      have hv : i.val = cut.val := congrArg Fin.val h
      omega
    have hb : i ≠ (adjacentPositionOfIndex cut).right := by
      intro h
      have hv : i.val = cut.val + 1 := congrArg Fin.val h
      omega
    simpa only [cutFactor, ite_true, adjacentTransposition] using
      Equiv.swap_apply_of_ne_of_ne ha hb
  · have hcut : 0 < cut.val := by omega
    apply Fin.ext
    rw [cutFactor, ite_eq_right (by decide : (2 : ℕ) ≠ 1), columnPieriFactor_apply_val cut hcut]
    split_ifs <;> omega

/-- Macdonald's formula for the product of the increasing factors on spaced cuts. -/
theorem schubert_spaced_cut_product {n r : ℕ} (hr : r = 1 ∨ r = 2)
    (cuts : List (Fin (n - 1))) (hpos : ∀ k ∈ cuts, r ≤ k.val + 1)
    (hsep : cuts.Pairwise (fun a b => a.val + r + 1 ≤ b.val)) :
    schubert ℤ (ofFinite n (cuts.map (cutFactor r)).prod) =
      (cuts.map (fun k => schubert ℤ (ofFinite n (cutFactor r k)))).prod := by
  apply block_product cuts (fun k => k.val + 1 - r) (fun k => k.val + 2) (cutFactor r)
  · exact hsep.imp (fun h => by omega)
  · exact fun k hk i hi => cutFactor_fixes hr k (hpos k hk) i (Or.inl hi)
  · exact fun k hk i hi => cutFactor_fixes hr k (hpos k hk) i (Or.inr hi)

/-- The same product identity in the finite coinvariant algebra. -/
theorem spacedCutProduct {n r : ℕ} (hr : r = 1 ∨ r = 2)
    (cuts : List (Fin (n - 1))) (hpos : ∀ k ∈ cuts, r ≤ k.val + 1)
    (hsep : cuts.Pairwise (fun a b => a.val + r + 1 ≤ b.val)) :
    coinvariantSchubertBasis ℤ n (cuts.map (cutFactor r)).prod =
      (cuts.map (fun k => coinvariantSchubertBasis ℤ n (cutFactor r k))).prod := by
  have hfinite : finiteSchubert ℤ n (cuts.map (cutFactor r)).prod =
      (cuts.map (fun k => finiteSchubert ℤ n (cutFactor r k))).prod := by
    apply initialRename_injective n
    rw [initialRename_finiteSchubert, map_list_prod]
    simp only [List.map_map, Function.comp_def, initialRename_finiteSchubert]
    exact schubert_spaced_cut_product hr cuts hpos hsep
  rw [coinvariantSchubertBasis_apply, hfinite, map_list_prod]
  simp only [List.map_map, Function.comp_def, coinvariantSchubertBasis_apply]

private theorem length_cutFactor {n r : ℕ} (hr : r = 1 ∨ r = 2) (k : Fin (n - 1))
    (hpos : r ≤ k.val + 1) : Schubert.FinPermutation.length (cutFactor r k) = r := by
  have hsimple (a : AdjacentPosition n) : Schubert.FinPermutation.length
      (adjacentTransposition a) = 1 := by
    have h := length_rightAdjacentSwap_of_ascent (Equiv.refl (Fin n)) a a.left_lt_right
    simpa only [length_refl, Nat.zero_add, rightAdjacentSwap, Equiv.trans_refl] using h.symm
  rcases hr with rfl | rfl
  · exact hsimple _
  · let j : Fin (n - 1) := ⟨k.val - 1, (Nat.sub_le _ _).trans_lt k.isLt⟩
    let a := adjacentPositionOfIndex j
    let b := adjacentPositionOfIndex k
    have hmid : a.right = b.left := Fin.ext (by
      change k.val - 1 + 1 = k.val
      omega)
    have hfar₁ : b.right ≠ a.left := by
      intro h
      have hv : k.val + 1 = k.val - 1 := congrArg Fin.val h
      omega
    have hfar₂ : b.right ≠ a.right := hmid ▸ b.left_ne_right.symm
    have hascent : adjacentTransposition a b.left < adjacentTransposition a b.right := by
      rw [← hmid, adjacentTransposition, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hfar₁ hfar₂]
      change k.val - 1 < k.val + 1
      omega
    have h := length_rightAdjacentSwap_of_ascent (adjacentTransposition a) b hascent
    rw [hsimple] at h
    exact h.symm

/-- A product of the factors on spaced cuts has the sum of their inversion lengths. -/
theorem length_spacedCutProduct {n r : ℕ} (hr : r = 1 ∨ r = 2)
    (cuts : List (Fin (n - 1))) (hpos : ∀ k ∈ cuts, r ≤ k.val + 1)
    (hsep : cuts.Pairwise (fun a b => a.val + r + 1 ≤ b.val)) :
    Schubert.FinPermutation.length (cuts.map (cutFactor r)).prod = r * cuts.length := by
  have hdegree : (schubert ℤ (ofFinite n (cuts.map (cutFactor r)).prod)).IsHomogeneous
      (r * cuts.length) := by
    rw [schubert_spaced_cut_product hr cuts hpos hsep]
    clear hsep
    induction cuts with
    | nil => simpa only [List.map_nil, List.prod_nil, List.length_nil, Nat.mul_zero] using
        (MvPolynomial.isHomogeneous_one ℕ+ ℤ)
    | cons k rest ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, Nat.mul_succ, Nat.add_comm]
      have hk := schubert_isHomogeneous (R := ℤ) (ofFinite n (cutFactor r k))
      rw [length_ofFinite] at hk
      change (schubert ℤ (ofFinite n (cutFactor r k))).IsHomogeneous
        (Schubert.FinPermutation.length (cutFactor r k)) at hk
      rw [length_cutFactor hr k (hpos k List.mem_cons_self)] at hk
      exact hk.mul (ih (fun j hj => hpos j (List.mem_cons_of_mem _ hj)))
  have h := schubert_isHomogeneous (R := ℤ) (ofFinite n (cuts.map (cutFactor r)).prod)
  have hn := schubert_ne_zero (R := ℤ) (ofFinite n (cuts.map (cutFactor r)).prod)
  have hlength := (h.totalDegree hn).symm.trans (hdegree.totalDegree hn)
  rw [length_ofFinite] at hlength
  exact hlength

end SchubertPolynomial
