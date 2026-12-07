import SchubertSandwich.RelativizedClasses.Counting
import SchubertSandwich.RelativizedClasses.DecisionBridge

/-! # Parity counting and polynomial-time many-one reductions

A parity language asks whether a polynomial witness count is odd. GapP functions are integer
differences of two such counts, and many-one reductions preserve membership through one FP map.
-/

noncomputable section

namespace RelativizedClasses

open Complexity

/-- Integer differences of two machine-defined polynomial witness counts. -/
def GapP : Set (List Bool → ℤ) :=
  {f | ∃ positive negative : List Bool → ℕ, positive ∈ SharpP ∧ negative ∈ SharpP ∧
    ∀ x, f x = (positive x : ℤ) - (negative x : ℤ)}

/-- Languages recognized by the oddness of a polynomial witness count. -/
def ParityP : Set Language :=
  {language | ∃ count : List Bool → ℕ, count ∈ SharpP ∧
    ∀ x, x ∈ language ↔ Odd (count x)}

/-- One polynomial-time input transformation preserving a decision language exactly. -/
structure ManyOneReduction (source target : Language) where
  /-- The query sent to the target language. -/
  query : List Bool → List Bool
  /-- The input transformation is computed in polynomial time. -/
  query_mem_FP : query ∈ FP
  /-- Membership is preserved on every raw input. -/
  correct : ∀ x, x ∈ source ↔ query x ∈ target

/-- Existence of a polynomial-time many-one reduction between languages. -/
def ManyOneReduces (source target : Language) : Prop := Nonempty (ManyOneReduction source target)

/-- Every parity language admits a polynomial-time many-one reduction to the target. -/
def ParityPHard (target : Language) : Prop :=
  ∀ source ∈ ParityP, ManyOneReduces source target

/-- A parity language hard for all other parity languages under polynomial-time many-one maps. -/
def ParityPComplete (target : Language) : Prop := target ∈ ParityP ∧ ParityPHard target

/-- Composing the query maps composes polynomial-time many-one reductions. -/
def ManyOneReduction.comp {first middle last : Language}
    (left : ManyOneReduction first middle) (right : ManyOneReduction middle last) :
    ManyOneReduction first last where
  query x := right.query (left.query x)
  query_mem_FP := mem_FP_comp left.query_mem_FP right.query_mem_FP
  correct x := (left.correct x).trans (right.correct (left.query x))

/-- Polynomial-time many-one reducibility is transitive. -/
theorem ManyOneReduces.trans {first middle last : Language}
    (hfirst : ManyOneReduces first middle) (hlast : ManyOneReduces middle last) :
    ManyOneReduces first last := by
  obtain ⟨left⟩ := hfirst
  obtain ⟨right⟩ := hlast
  exact ⟨left.comp right⟩

/-- A many-one reduction to a language in P gives a decision procedure in P. -/
theorem ManyOneReduction.mem_P {source target : Language}
    (reduction : ManyOneReduction source target) (htarget : target ∈ P) : source ∈ P := by
  exact mem_P_of_fpPred
    (((fpPred_of_mem_P htarget).comp reduction.query_mem_FP).of_iff
      fun x => (reduction.correct x).symm)

end RelativizedClasses
