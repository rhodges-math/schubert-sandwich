import SchubertSandwich.Permanents.MatrixCNFMatching

/-! # The assignment bijection for a square Boolean matrix

The true variables select exactly one incident edge at each row and at each column,
and therefore determine a unique perfect matching.
-/

namespace Permanents

open Complexity.SAT Complexity.SAT.Tableau

private def edgeIdentity {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    (bits : Fin (edgeCount A) → Bool) (column : Bool) (i : Fin n) (e : Edge A) : Prop :=
  (if column then e.val.2 = i else e.val.1 = i) ∧ bits (matrixVariableEquiv A e) = true

private theorem exactlyOne_incident {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    (bits : Fin (edgeCount A) → Bool) (column : Bool) (i : Fin n) :
    CNF.eval (List.ofFn bits) (exactlyOne (matrixIncidentVariables A column i)) = true ↔
      ∃! e : Edge A, edgeIdentity bits column i e := by
  let vars := matrixIncidentVariables A column i
  have hmem (e : Edge A) :
      (matrixVariableEquiv A e).val ∈ vars ↔
        (if column then e.val.2 = i else e.val.1 = i) := by
    rw [mem_matrixIncidentVariables]
    refine ⟨?_, fun he => ⟨e, rfl, he⟩⟩
    rintro ⟨f, he, hf⟩
    have hfe := (matrixVariableEquiv A).injective (Fin.ext he)
    rwa [hfe] at hf
  have hread (e : Edge A) :
      Assignment.get (List.ofFn bits) (matrixVariableEquiv A e).val =
        bits (matrixVariableEquiv A e) := assignment_get_ofFn bits (matrixVariableEquiv A e)
  rw [exactlyOne_sat]
  constructor
  · rintro ⟨⟨v, hv, ht⟩, hpair⟩
    obtain ⟨e, rfl, he⟩ := (mem_matrixIncidentVariables column i v).mp hv
    refine ⟨e, ⟨he, (hread e).symm ▸ ht⟩, ?_⟩
    intro f hf
    apply (matrixVariableEquiv A).injective
    apply Fin.ext
    exact atMostOne_unique hpair ((hmem f).mpr hf.1) hv ((hread f).trans hf.2) ht
  · rintro ⟨e, he, hu⟩
    refine ⟨⟨(matrixVariableEquiv A e).val, (hmem e).mpr he.1, (hread e).trans he.2⟩, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab only
    have hma : vars[a] ∈ vars := List.getElem_mem ha
    have hmb : vars[b] ∈ vars := List.getElem_mem hb
    obtain ⟨ea, hva, hia⟩ := (mem_matrixIncidentVariables column i vars[a]).mp hma
    obtain ⟨eb, hvb, hib⟩ := (mem_matrixIncidentVariables column i vars[b]).mp hmb
    have hea : edgeIdentity bits column i ea := ⟨hia, by
      rw [← hread, hva]
      exact only.1⟩
    have heb : edgeIdentity bits column i eb := ⟨hib, by
      rw [← hread, hvb]
      exact only.2⟩
    have hv : vars[a] = vars[b] := hva.symm.trans (hvb ▸
      congrArg (fun f : Edge A => (matrixVariableEquiv A f).val)
        ((hu ea hea).trans (hu eb heb).symm))
    let ia : Fin vars.length := ⟨a, ha⟩
    let ib : Fin vars.length := ⟨b, hb⟩
    have hij : ia = ib := (List.nodup_iff_injective_getElem.mp
      (matrixIncidentVariables_nodup A column i)) hv
    exact (Nat.ne_of_lt hab) (congrArg Fin.val hij)

private theorem matrixMatchingCNF_eval {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (bits : Fin (edgeCount A) → Bool) :
    CNF.eval (List.ofFn bits) (matrixMatchingCNF A) = true ↔
      ∀ (column : Bool) (i : Fin n), ∃! e : Edge A, edgeIdentity bits column i e := by
  simp only [matrixMatchingCNF, CNF.eval_append, Bool.and_eq_true, cnf_eval_flatMap,
    List.all_eq_true, List.mem_finRange, true_implies, exactlyOne_incident]
  exact ⟨fun h column => by cases column; exact h.1; exact h.2,
    fun h => ⟨h false, h true⟩⟩

private noncomputable def assignmentRow {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    (a : FiniteSatisfyingAssignment (edgeCount A) (matrixMatchingCNF A))
    (i : Fin n) : Edge A :=
  ((matrixMatchingCNF_eval A a.val).mp a.property false i).exists.choose

private theorem assignmentRow_spec {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    (a : FiniteSatisfyingAssignment (edgeCount A) (matrixMatchingCNF A))
    (i : Fin n) : edgeIdentity a.val false i (assignmentRow a i) :=
  ((matrixMatchingCNF_eval A a.val).mp a.property false i).exists.choose_spec

private noncomputable def assignmentMatching {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    (a : FiniteSatisfyingAssignment (edgeCount A) (matrixMatchingCNF A)) :
    PerfectMatching A := by
  classical
  have h := (matrixMatchingCNF_eval A a.val).mp a.property
  let row := assignmentRow a
  have hrow := assignmentRow_spec a
  let f (i : Fin n) : Fin n := (row i).val.2
  have hf : Function.Bijective f := by
    constructor
    · intro i j hval
      have hi : edgeIdentity a.val true (f i) (row i) := ⟨rfl, (hrow i).2⟩
      have hj : edgeIdentity a.val true (f i) (row j) := ⟨hval.symm, (hrow j).2⟩
      have heq := (h true (f i)).unique hi hj
      exact (hrow i).1.symm.trans ((congrArg (fun e : Edge A => e.val.1) heq).trans (hrow j).1)
    · intro j
      obtain ⟨e, he, _⟩ := h true j
      let i := e.val.1
      have he' : edgeIdentity a.val false i e := ⟨rfl, he.2⟩
      have heq := (h false i).unique (hrow i) he'
      exact ⟨i, (congrArg (fun t : Edge A => t.val.2) heq).trans he.1⟩
  refine ⟨Equiv.ofBijective f hf, fun i => ?_⟩
  change A i (row i).val.2 = true
  exact ((congrArg (fun r => A r (row i).val.2) (hrow i).1.symm).trans (row i).property)

private theorem assignmentMatching_selects {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    (a : FiniteSatisfyingAssignment (edgeCount A) (matrixMatchingCNF A)) (e : Edge A) :
    a.val (matrixVariableEquiv A e) = true ↔
      (assignmentMatching a).val e.val.1 = e.val.2 := by
  classical
  let h := (matrixMatchingCNF_eval A a.val).mp a.property
  let picked := assignmentRow a e.val.1
  have hp := assignmentRow_spec a e.val.1
  change a.val (matrixVariableEquiv A e) = true ↔ picked.val.2 = e.val.2
  constructor
  · intro ht
    exact congrArg (fun e : Edge A => e.val.2)
      ((h false e.val.1).unique hp ⟨rfl, ht⟩)
  · intro hcol
    have he : picked = e := Subtype.ext (Prod.ext hp.1 hcol)
    rw [← he]
    exact hp.2

private def matchingAssignment {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    (p : PerfectMatching A) : FiniteSatisfyingAssignment (edgeCount A) (matrixMatchingCNF A) := by
  let bits (v : Fin (edgeCount A)) : Bool :=
    let e := (matrixVariableEquiv A).symm v
    decide (p.val e.val.1 = e.val.2)
  have hread (e : Edge A) :
      bits (matrixVariableEquiv A e) = true ↔ p.val e.val.1 = e.val.2 := by
    simp only [bits, Equiv.symm_apply_apply, decide_eq_true_eq]
  refine ⟨bits, (matrixMatchingCNF_eval A bits).mpr fun column i => ?_⟩
  cases column
  · let e : Edge A := ⟨(i, p.val i), p.property i⟩
    refine ⟨e, ⟨rfl, (hread e).mpr rfl⟩, fun f hf => Subtype.ext (Prod.ext hf.1 ?_)⟩
    exact ((hread f).mp hf.2).symm.trans (congrArg p.val hf.1)
  · let row := p.val.symm i
    have hp : p.val row = i := p.val.apply_symm_apply i
    let e : Edge A := ⟨(row, i), hp ▸ p.property row⟩
    refine ⟨e, ⟨rfl, (hread e).mpr hp⟩, fun f hf => Subtype.ext (Prod.ext ?_ hf.1)⟩
    exact p.val.injective (((hread f).mp hf.2).trans (hf.1.trans hp.symm))

/-- Assignments of the row and column formula are in bijection with perfect matchings. -/
noncomputable def matchingCNFEquiv {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    FiniteSatisfyingAssignment (edgeCount A) (matrixMatchingCNF A) ≃ PerfectMatching A where
  toFun := assignmentMatching
  invFun := matchingAssignment
  left_inv a := by
    apply Subtype.ext
    funext v
    let e := (matrixVariableEquiv A).symm v
    have hv : v = matrixVariableEquiv A e := (Equiv.apply_symm_apply _ _).symm
    rw [hv]
    apply Bool.eq_iff_iff.mpr
    change decide ((assignmentMatching a).val
      ((matrixVariableEquiv A).symm (matrixVariableEquiv A e)).val.1 =
      ((matrixVariableEquiv A).symm (matrixVariableEquiv A e)).val.2) = true ↔ _
    simpa only [Equiv.symm_apply_apply, decide_eq_true_eq] using
      (assignmentMatching_selects a e).symm
  right_inv p := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    let e : Edge A := ⟨(i, p.val i), p.property i⟩
    apply (assignmentMatching_selects (matchingAssignment p) e).mp
    change decide (p.val (((matrixVariableEquiv A).symm (matrixVariableEquiv A e)).val.1) =
      ((matrixVariableEquiv A).symm (matrixVariableEquiv A e)).val.2) = true
    simp only [Equiv.symm_apply_apply, e, decide_true]

/-- A square Boolean matrix gives a 3-CNF whose satisfying assignments count its permanent. -/
def matrixCNF {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) : ℕ × CNF :=
  threeCNFNormalize (edgeCount A) (matrixMatchingCNF A)

/-- All variables are declared, and the number of satisfying assignments is the permanent. -/
theorem matrixCNF_spec {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    CNFInWidth (matrixCNF A).1 (matrixCNF A).2 ∧ CNFThree (matrixCNF A).2 ∧
      countCNF (matrixCNF A).1 (matrixCNF A).2 = permanent01 A := by
  have h := threeCNFNormalize_spec (edgeCount A) (matrixMatchingCNF A)
    (matrixMatchingCNF_inWidth A)
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  rw [permanent01_eq_card A]
  unfold countCNF
  exact (Fintype.card_congr (matchingCNFEquiv A)).trans
    (congrArg (@Fintype.card (PerfectMatching A)) (Subsingleton.elim _ _))

end Permanents
