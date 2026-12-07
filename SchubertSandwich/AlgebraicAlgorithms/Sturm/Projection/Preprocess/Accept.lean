import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Preprocess.Checks
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Preprocess.Key

/-! # The eight checked fields of one proposed preprocessing record -/

namespace RelativizedClasses

open PolynomialSystems Polynomial

/-- All checks read the sites associated with the current proposed record. -/
def SturmPreprocessColumnData {R : Type*} [CommRing R] (f : R →+* ℝ) (p g : Polynomial R)
    {e : ℕ} (key : SturmPreprocessKey e) (present : Fin 8 → Fin (2 ^ e) → Bool) : Prop :=
  ∀ check j, present check j =
    (evaluationSign (f (sturmProjectionColumn p g (sturmPreprocessCheckSite key check j)))).isSome

/-- The eight degree and common-factor checks that a preprocessing key must pass on the projected
presence table. -/
structure SturmPreprocessAccept {e : ℕ} (key : SturmPreprocessKey e)
    (present : Fin 8 → Fin (2 ^ e) → Bool) : Prop where
  root : SturmHighestAccept (present 0) (key.1.1 0) false
  derivative : SturmHighestAccept (present 1) (key.1.1 1) key.2.1
  repeated : SturmFirstAccept (present 2) (key.1.1 0) (key.1.1 2)
  squarefree : SturmHighestAccept (present 3) (key.1.1 3) false
  test : SturmHighestAccept (present 4) (key.1.1 4) key.2.2
  common : SturmFirstAccept (present 5) (key.1.1 3) (key.1.1 5)
  first : SturmHighestAccept (present 6) (key.1.1 6) false
  dividend : SturmHighestAccept (present 7) (key.1.1 7) key.1.2

/-- One guard computation handles both scan types. -/
def sturmPreprocessCheckAccept {e : ℕ} (key : SturmPreprocessKey e)
    (present : Fin 8 → Fin (2 ^ e) → Bool) (check : Fin 8) : Prop :=
  if check.val = 2 then SturmFirstAccept (present check) (key.1.1 0) (key.1.1 check)
  else if check.val = 5 then SturmFirstAccept (present check) (key.1.1 3) (key.1.1 check)
  else SturmHighestAccept (present check) (key.1.1 check)
    (if check.val = 1 then key.2.1 else if check.val = 4 then key.2.2 else if check.val
      = 7 then key.1.2 else false)

/-- A preprocessing key is accepted exactly when each of its eight indexed checks passes. -/
theorem sturmPreprocessAccept_iff_checks {e : ℕ} (key : SturmPreprocessKey e)
    (present : Fin 8 → Fin (2 ^ e) → Bool) :
    SturmPreprocessAccept key present ↔ ∀ check, sturmPreprocessCheckAccept key present check := by
  constructor
  · intro h check
    fin_cases check
    · exact h.root
    · exact h.derivative
    · exact h.repeated
    · exact h.squarefree
    · exact h.test
    · exact h.common
    · exact h.first
    · exact h.dividend
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7⟩

/-- The record used by the exact endpoint polynomial recovery. -/
noncomputable def sturmPreprocessKeyOfTags {e : ℕ} (p g : Polynomial ℝ)
    (h : (SymbolicSturmRow.tarskiTags p g).Fits (2 ^ e)) : SturmPreprocessKey e :=
  ((SymbolicSturmRow.tarskiTags p g).bounded h, decide (p.derivative = 0), decide (g = 0))

/-- A wrong zero-root record is rejected by the first degree check alone. -/
theorem sturmPreprocessAccept_not_rootZero {R : Type*} [CommRing R] (f : R →+* ℝ)
    (p g : Polynomial R)
    {e : ℕ} (key : SturmPreprocessKey e) (present : Fin 8 → Fin (2 ^ e) → Bool)
    (hData : SturmPreprocessColumnData f p g key present) (h : SturmPreprocessAccept key present) :
    p.map f ≠ 0 := by
  intro h0
  have hRead := hData 0 (key.1.1 0)
  have hRoot : present 0 (key.1.1 0) = true := h.root.1
  change present 0 (key.1.1 0) = (evaluationSign (f (p.coeff (key.1.1 0).val))).isSome at hRead
  rw [← Polynomial.coeff_map, h0, coeff_zero, show evaluationSign (0 : ℝ) = none by
    simp [evaluationSign]] at hRead
  exact Bool.false_ne_true (hRead.symm.trans hRoot)

end RelativizedClasses
