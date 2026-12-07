import SchubertSandwich.Permanents.Interval
import SchubertSandwich.Permanents.MatrixCNFNormalize
import Complexitylib.SAT.CookLevin
import Mathlib.Data.Finset.Sort

/-! # The Boolean formula for perfect matchings

Only true entries receive variables, in row-major order. Each row and column
contributes its positive disjunction and the binary exclusions for its pairs.
-/

namespace Permanents

open Complexity.SAT Complexity.SAT.Tableau

private def trueCellPositions {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    Finset (Fin (n * n)) :=
  Finset.univ.filter (fun i => let p := finProdFinEquiv.symm i; A p.1 p.2 = true)

private def edgePositionEquiv {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    Edge A ≃ ↥(trueCellPositions A) where
  toFun e := ⟨finProdFinEquiv e.val, by
    simp only [trueCellPositions, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.symm_apply_apply]
    exact e.property⟩
  invFun i := ⟨finProdFinEquiv.symm i.val, by
    have hm := i.property
    simpa only [trueCellPositions, Finset.mem_filter, Finset.mem_univ, true_and] using hm⟩
  left_inv e := Subtype.ext (Equiv.symm_apply_apply finProdFinEquiv e.val)
  right_inv i := Subtype.ext (Equiv.apply_symm_apply finProdFinEquiv i.val)

private def cellOrderIso {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    Fin (edgeCount A) ≃o ↥(trueCellPositions A) :=
  (trueCellPositions A).orderIsoOfFin (by
    rw [edgeCount_eq_card, Fintype.card_congr (edgePositionEquiv A), Fintype.card_coe])

/-- The sorted true entries are exactly the variables of the matching formula. -/
def matrixVariableEquiv {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    Edge A ≃ Fin (edgeCount A) :=
  (edgePositionEquiv A).trans (cellOrderIso A).symm.toEquiv

/-- The variable number counts true entries strictly earlier in row-major order. -/
theorem matrixVariableEquiv_val {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (e : Edge A) :
    (matrixVariableEquiv A e).val =
      ((Finset.univ : Finset (Fin (n * n))).filter fun i =>
        i < finProdFinEquiv e.val ∧
          A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 = true).card := by
  let order := cellOrderIso A
  let target := edgePositionEquiv A e
  let rank := order.symm target
  have heq : order rank = target := order.apply_symm_apply target
  let smaller := (trueCellPositions A).filter (fun i => i < target.val)
  have hm (k : Fin (edgeCount A)) : k < rank ↔ (order k).val ∈ smaller := by
    rw [Finset.mem_filter, and_iff_right (order k).property]
    rw [← heq]
    exact order.lt_iff_lt.symm
  let f : {k : Fin (edgeCount A) // k.val < rank.val} ≃ ↥smaller := {
    toFun := fun k => ⟨(order k.val).val, (hm k.val).mp k.property⟩
    invFun := fun j => by
      have hp := (Finset.mem_filter.mp j.property).1
      let a : ↥(trueCellPositions A) := ⟨j.val, hp⟩
      exact ⟨order.symm a, (hm _).mpr (by
        rw [order.apply_symm_apply]
        exact j.property)⟩
    left_inv := fun k => Subtype.ext (order.symm_apply_apply k.val)
    right_inv := fun j => by
      apply Subtype.ext
      let a : ↥(trueCellPositions A) := ⟨j.val, (Finset.mem_filter.mp j.property).1⟩
      change (order (order.symm a)).val = j.val
      rw [order.apply_symm_apply] }
  change rank.val = _
  rw [← Fintype.card_fin_lt_of_le rank.isLt.le, Fintype.card_congr f, Fintype.card_coe]
  congr 1
  ext i
  simp only [smaller, trueCellPositions, Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_comm

/-- List the incident true-entry variables of a given row or column. -/
def matrixIncidentVariables {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (column : Bool) (i : Fin n) : List ℕ :=
  ((List.finRange (edgeCount A)).filter fun var =>
    let p := ((matrixVariableEquiv A).symm var).val
    if column then decide (p.2 = i) else decide (p.1 = i)).map Fin.val

/-- Membership in a row's or column's list is precisely incidence to that row or column. -/
theorem mem_matrixIncidentVariables {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    (column : Bool) (i : Fin n) (j : ℕ) :
    j ∈ matrixIncidentVariables A column i ↔
      ∃ e : Edge A, (matrixVariableEquiv A e).val = j ∧
        (if column then e.val.2 = i else e.val.1 = i) := by
  unfold matrixIncidentVariables
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  constructor
  · rintro ⟨var, hvar, rfl⟩
    refine ⟨(matrixVariableEquiv A).symm var, ?_, ?_⟩
    · rw [Equiv.apply_symm_apply]
    · cases column <;> exact decide_eq_true_eq.mp hvar
  · rintro ⟨e, rfl, he⟩
    refine ⟨matrixVariableEquiv A e, ?_, rfl⟩
    rw [Equiv.symm_apply_apply]
    cases column <;> exact decide_eq_true he

/-- No row or column lists a variable twice. -/
theorem matrixIncidentVariables_nodup {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (column : Bool) (i : Fin n) : (matrixIncidentVariables A column i).Nodup := by
  unfold matrixIncidentVariables
  exact (List.Nodup.filter _ (List.nodup_finRange _)).map Fin.val_injective

/-- The conjunction of the row and column exactly-one constraints. -/
def matrixMatchingCNF {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) : CNF :=
  ((List.finRange n).flatMap fun i => exactlyOne (matrixIncidentVariables A false i)) ++
    (List.finRange n).flatMap fun i => exactlyOne (matrixIncidentVariables A true i)

private theorem exactlyOne_inWidth {width : ℕ} {vars : List ℕ}
    (h : ∀ v ∈ vars, v < width) : CNFInWidth width (exactlyOne vars) := by
  have hpair : CNFInWidth width (atMostOne vars) := by
    induction vars with
    | nil => exact fun c hc => (List.not_mem_nil hc).elim
    | cons v vs ih =>
      intro c hc lit hl
      rw [atMostOne, List.mem_append] at hc
      rcases hc with hm | hr
      · obtain ⟨other, ho, rfl⟩ := List.mem_map.mp hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact h v (List.mem_cons_self ..)
        · exact h other (List.mem_cons_of_mem _ ho)
      · exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) c hr lit hl
  intro c hc lit hl
  rw [exactlyOne, List.mem_cons] at hc
  rcases hc with rfl | hc
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
    exact h v hv
  · exact hpair c hc lit hl

/-- Every literal in the matching CNF has the number of a true entry. -/
theorem matrixMatchingCNF_inWidth {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    CNFInWidth (edgeCount A) (matrixMatchingCNF A) := by
  have hi (column : Bool) (i : Fin n) :
      CNFInWidth (edgeCount A) (exactlyOne (matrixIncidentVariables A column i)) :=
    exactlyOne_inWidth (fun j hj => by
      obtain ⟨e, rfl, _⟩ := (mem_matrixIncidentVariables column i j).mp hj
      exact (matrixVariableEquiv A e).isLt)
  intro c hc lit hl
  rw [matrixMatchingCNF, List.mem_append] at hc
  rcases hc with hc | hc
  · obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp hc
    exact hi false i c hm lit hl
  · obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp hc
    exact hi true i c hm lit hl

/-- A row or column with no true entries contributes the empty at-least-one clause. -/
theorem matrixMatchingCNF_nil_mem {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    (column : Bool) (i : Fin n) (h : ∀ j, (if column then A j i else A i j) = false) :
    [] ∈ matrixMatchingCNF A := by
  have hvars : matrixIncidentVariables A column i = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨e, _, he⟩ := (mem_matrixIncidentVariables column i v).mp hv
    rcases e with ⟨⟨a, b⟩, hentry⟩
    cases column
    · change a = i at he
      have hz : A i b = false := h b
      exact Bool.false_ne_true (hz.symm.trans (he ▸ hentry))
    · change b = i at he
      have hz : A a i = false := h a
      exact Bool.false_ne_true (hz.symm.trans (he ▸ hentry))
  have hempty : [] ∈ exactlyOne (matrixIncidentVariables A column i) := by
    rw [hvars]
    exact List.mem_cons_self
  have hblock : [] ∈ (List.finRange n).flatMap
      (fun j => exactlyOne (matrixIncidentVariables A column j)) :=
    List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hempty⟩
  cases column
  · exact List.mem_append_left _ hblock
  · exact List.mem_append_right _ hblock

end Permanents
