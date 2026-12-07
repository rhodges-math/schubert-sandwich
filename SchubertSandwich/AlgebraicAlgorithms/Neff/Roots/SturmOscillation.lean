
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Contours.Oscillations
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Variation
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.DegreeScan
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Pairwise
import Mathlib.Topology.Order.IntermediateValue

/-! # A large variation drop produces a root of a linear quotient -/

namespace PolynomialSystems

open Polynomial Finset
open scoped Polynomial BigOperators

private theorem signVariation_map_some_flipIndices (values : List Bool) :
    signVariation (values.map some) =
      (flipIndices (values.length - 1) (fun i => values.getD i false)).card := by
  induction values with
  | nil =>
    have hnil : signVariation [] = 0 := by
      simpa only [signVariation, List.filterMap, id] using signVariation_singleton none
    simp [hnil, flipIndices]
  | cons left rest ih =>
    cases rest with
    | nil => simp [flipIndices]
    | cons right rest =>
      simp only [List.map_cons, signVariation_cons_pair]
      change (if left = right then 0 else 1) + signVariation ((right :: rest).map some) = _
      rw [ih]
      have hc (m : ℕ) (f : ℕ → Prop) [DecidablePred f] :
          ((range m).filter f).card = ∑ i ∈ range m, if f i then 1 else 0 :=
        (Finset.sum_boole (R := ℕ) f (range m)).symm
      simp only [flipIndices, List.length_cons, Nat.add_sub_cancel, hc]
      rw [Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      by_cases h : left = right <;> simp [h, Nat.one_add]

private theorem mul_neg_of_opposite_signs {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : decide (0 < x) ≠ decide (0 < y)) : x * y < 0 := by
  rcases lt_or_gt_of_ne hx with hnx | hpx <;> rcases lt_or_gt_of_ne hy with hny | hpy
  · simp [hnx.not_gt, hny.not_gt] at h
  · exact mul_neg_of_neg_of_pos hnx hpy
  · exact mul_neg_of_pos_of_neg hpx hny
  · simp [hpx, hpy] at h

private theorem mul_pos_of_equal_signs {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : decide (0 < x) = decide (0 < y)) : 0 < x * y := by
  rcases lt_or_gt_of_ne hx with hnx | hpx <;> rcases lt_or_gt_of_ne hy with hny | hpy
  · exact mul_pos_of_neg_of_neg hnx hny
  · simp [hnx.not_gt, hpy] at h
  · simp [hpx, hny.not_gt] at h
  · exact mul_pos hpx hpy

private theorem quotient_lt_zero_of_two_sign_changes {a b c : ℝ[X]} {t : ℝ}
    (h : b.eval t * (a / b).eval t = a.eval t + c.eval t)
    (hna : a.eval t ≠ 0) (hnb : b.eval t ≠ 0) (hnc : c.eval t ≠ 0)
    (h₁ : decide (0 < a.eval t) ≠ decide (0 < b.eval t))
    (h₂ : decide (0 < b.eval t) ≠ decide (0 < c.eval t)) :
    (a / b).eval t < 0 := by
  have hprod : (b.eval t) ^ 2 * (a / b).eval t < 0 := calc
    _ = (b.eval t * (a / b).eval t) * b.eval t := by ring
    _ = (a.eval t + c.eval t) * b.eval t := by rw [h]
    _ = a.eval t * b.eval t + b.eval t * c.eval t := by ring
    _ < 0 := add_neg (mul_neg_of_opposite_signs hna hnb h₁)
      (mul_neg_of_opposite_signs hnb hnc h₂)
  by_contra! hn
  exact hprod.not_ge (mul_nonneg (sq_nonneg _) hn)

private theorem quotient_pos_of_two_equal_signs {a b c : ℝ[X]} {t : ℝ}
    (h : b.eval t * (a / b).eval t = a.eval t + c.eval t)
    (hna : a.eval t ≠ 0) (hnb : b.eval t ≠ 0) (hnc : c.eval t ≠ 0)
    (h₁ : decide (0 < a.eval t) = decide (0 < b.eval t))
    (h₂ : decide (0 < b.eval t) = decide (0 < c.eval t)) :
    0 < (a / b).eval t := by
  have hprod : 0 < (b.eval t) ^ 2 * (a / b).eval t := calc
    0 < a.eval t * b.eval t + b.eval t * c.eval t :=
      add_pos (mul_pos_of_equal_signs hna hnb h₁) (mul_pos_of_equal_signs hnb hnc h₂)
    _ = (a.eval t + c.eval t) * b.eval t := by ring
    _ = (b.eval t * (a / b).eval t) * b.eval t := by rw [h]
    _ = _ := by ring
  by_contra! hn
  exact hprod.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn)

/-- The sign variation between regular endpoints forces a zero of a linear quotient
in the open interval when its drop exceeds half the initial degree plus one half. -/
theorem exists_linear_sturm_quotient_in_Ioo {p q : ℝ[X]} (hp : p ≠ 0)
    (hdeg : q.natDegree < p.natDegree) {left right : ℝ} (hlr : left < right)
    (hleft : ∀ f ∈ sturmSeq p q, f.eval left ≠ 0)
    (hright : ∀ f ∈ sturmSeq p q, f.eval right ≠ 0)
    (hvariation : p.natDegree + 1 < 2 * (sturmVariation p q left - sturmVariation p q right)) :
    ∃ (pre tail : List ℝ[X]) (a b c : ℝ[X]),
      sturmSeq p q = pre ++ a :: b :: c :: tail ∧
        a.natDegree = b.natDegree + 1 ∧
        ∃ x ∈ Set.Ioo left right, (a / b).IsRoot x := by
  let chain := sturmSeq p q
  let row := fun i : ℕ => chain.getD i 0
  let degree := fun i : ℕ => (row i).natDegree
  let length := chain.length - 1
  let signs := fun x i => (chain.map fun f => decide (0 < f.eval x)).getD i false
  have hrow (i : ℕ) (hi : i < chain.length) : row i = chain[i] := by
    simp [row, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hsign (x : ℝ) (i : ℕ) (hi : i < chain.length) :
      signs x i = decide (0 < (row i).eval x) := by
    simp [signs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hrow i hi]
  have hV (x : ℝ) (hregular : ∀ f ∈ chain, f.eval x ≠ 0) :
      sturmVariation p q x = (flipIndices length (signs x)).card := by
    have heq : sturmSignList p q x = (chain.map fun f => decide (0 < f.eval x)).map some := by
      unfold sturmSignList
      rw [List.map_map]
      apply List.map_congr_left
      intro f hf
      simp [evaluationSign, hregular f hf]
    rw [sturmVariation, heq]
    simpa only [List.length_map] using
      signVariation_map_some_flipIndices (chain.map fun f => decide (0 < f.eval x))
  have hhead : degree 0 = p.natDegree := by
    change ((sturmSeq p q).getD 0 0).natDegree = _
    rw [sturmSeq_cons hp, List.getD_cons_zero]
  have hdegrees (i : ℕ) (hi : i < length) : degree (i + 1) < degree i := by
    have hlen : i + 1 < chain.length := by dsimp [length] at hi; omega
    have hil : i < chain.length := by omega
    have hchain := sturmSeq_pairwise_degree p q (fun _ => hdeg)
    have hlt := hchain.rel_get_of_lt (a := ⟨i, hil⟩) (b := ⟨i + 1, hlen⟩) (by simp)
    change (row (i + 1)).natDegree < (row i).natDegree
    rw [hrow i hil, hrow (i + 1) hlen]
    exact hlt
  have hV' : degree 0 + 1 < 2 * ((flipIndices length (signs left)).card -
      (flipIndices length (signs right)).card) := by
    rw [hhead, ← hV left hleft, ← hV right hright]
    exact hvariation
  obtain ⟨j, hj, hdrop⟩ := exists_unitDrop_of_oscillationIndices length
    (signs left) (signs right) degree hdegrees hV'
  obtain ⟨hjlen, i, hji, h₁, h₂, h₃, h₄⟩ := mem_oscillationIndices.mp hj
  have hj' : j + 1 < chain.length := by dsimp [length] at hjlen; omega
  have hilen : i < chain.length := by omega
  have hj'' : j < chain.length := by omega
  let a := row i
  let b := row j
  let c := row (j + 1)
  have hRows : chain = chain.take i ++ a :: b :: c :: chain.drop (j + 2) := by
    calc
      _ = chain.take i ++ chain.drop i := (List.take_append_drop _ _).symm
      _ = _ := by
        rw [List.drop_eq_getElem_cons hilen, hji,
          List.drop_eq_getElem_cons hj'', List.drop_eq_getElem_cons hj']
        simp [a, b, c, hrow i hilen, hrow j hj'', hrow (j + 1) hj']
  have hma : a ∈ chain := hRows.symm ▸ (List.mem_append.mpr (Or.inr (by simp)))
  have hmb : b ∈ chain := hRows.symm ▸ (List.mem_append.mpr (Or.inr (by simp)))
  have hmc : c ∈ chain := hRows.symm ▸ (List.mem_append.mpr (Or.inr (by simp)))
  have hmod : c = (-a) % b := sturmSeq_triple_eq_remainder _ _ _ _ _ hRows
  have hquot : b * (a / b) = a + c := by
    rw [hmod, neg_mod, ← sub_eq_add_neg]
    exact eq_sub_of_add_eq (EuclideanDomain.div_add_mod a b)
  have heval (x : ℝ) : b.eval x * (a / b).eval x = a.eval x + c.eval x := by
    simpa only [eval_mul, eval_add] using congrArg (Polynomial.eval x) hquot
  rw [hsign left i hilen, hsign left j hj''] at h₁
  rw [hsign left j hj'', hsign left (j + 1) hj'] at h₂
  rw [hsign right i hilen, hsign right j hj''] at h₃
  rw [hsign right j hj'', hsign right (j + 1) hj'] at h₄
  have hneg := quotient_lt_zero_of_two_sign_changes (heval left)
    (hleft _ hma) (hleft _ hmb) (hleft _ hmc) h₁ h₂
  have hpos := quotient_pos_of_two_equal_signs (heval right)
    (hright _ hma) (hright _ hmb) (hright _ hmc) h₃ h₄
  obtain ⟨x, hx, hz⟩ := intermediate_value_Icc hlr.le (a / b).continuousOn
    (show 0 ∈ Set.Icc ((a / b).eval left) ((a / b).eval right) from ⟨hneg.le, hpos.le⟩)
  refine ⟨chain.take i, chain.drop (j + 2), a, b, c, hRows, ?_, x, ?_, hz⟩
  · rw [show j - 1 = i by omega] at hdrop
    exact hdrop
  · exact ⟨hx.1.lt_of_ne (by rintro rfl; exact hneg.ne hz),
      hx.2.lt_of_ne (by rintro rfl; exact hpos.ne' hz)⟩

end PolynomialSystems
