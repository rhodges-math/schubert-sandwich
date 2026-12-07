import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedRootOrdinalFormula
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.EquivFin

/-! # Defining equivalence closure on a finite index set -/

namespace PolynomialSystems.OrderedPolynomialFormula

variable {m c : ℕ}

private def edgePattern (F : Fin c → Fin c → OrderedPolynomialFormula m)
    (B : Fin c → Fin c → Bool) : OrderedPolynomialFormula m :=
  .allFin c fun i => .allFin c fun j => if B i j then F i j else .neg (F i j)

private theorem holds_edgePattern {K : Type*} [Field K] [LinearOrder K]
    (F : Fin c → Fin c → OrderedPolynomialFormula m)
    (B : Fin c → Fin c → Bool) (x : Fin m → K) :
    (edgePattern F B).holds x ↔ ∀ i j, (F i j).holds x ↔ B i j = true := by
  simp only [edgePattern, holds_allFin]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  cases B i j <;> simp [holds]

/-- The equivalence closure of a finite family of edge formulas is
defined by a disjunction of its Boolean edge patterns. -/
noncomputable def graphEquivalence (F : Fin c → Fin c → OrderedPolynomialFormula m)
    (i j : Fin c) : OrderedPolynomialFormula m := by
  classical
  let E := Fin c → Fin c → Bool
  let e := (Fintype.equivFin E).symm
  exact .anyFin (Fintype.card E) fun k =>
    if Relation.EqvGen (fun a b => e k a b = true) i j then
      edgePattern F (e k) else .quantifierFree (.truth false)

/-- Interpretation of the finite graph formula is exactly equivalence
closure of the interpreted edges. -/
theorem holds_graphEquivalence {K : Type*} [Field K] [LinearOrder K]
    (F : Fin c → Fin c → OrderedPolynomialFormula m) (i j : Fin c) (x : Fin m → K) :
    (graphEquivalence F i j).holds x ↔ Relation.EqvGen (fun a b => (F a b).holds x) i j := by
  classical
  let E := Fin c → Fin c → Bool
  let e := (Fintype.equivFin E).symm
  unfold graphEquivalence
  rw [holds_anyFin]
  constructor
  · rintro ⟨k, hk⟩
    change (if Relation.EqvGen (fun a b => e k a b = true) i j then edgePattern F (e k)
      else .quantifierFree (.truth false)).holds x at hk
    by_cases h : Relation.EqvGen (fun a b => e k a b = true) i j
    · have hp := (holds_edgePattern F (e k) x).mp (by rwa [ite_eq_left h] at hk)
      exact Relation.EqvGen.mono (fun a b h => (hp a b).mpr h) _ _ h
    · rw [ite_eq_right h] at hk
      exact (Bool.false_ne_true hk).elim
  · intro h
    let B (a b : Fin c) := decide ((F a b).holds x)
    have hB (a b : Fin c) : (F a b).holds x ↔ B a b = true := by simp [B]
    have hG := Relation.EqvGen.mono (fun a b h => (hB a b).mp h) _ _ h
    refine ⟨e.symm B, ?_⟩
    rw [e.apply_symm_apply, ite_eq_left hG]
    exact (holds_edgePattern F B x).mpr hB

end PolynomialSystems.OrderedPolynomialFormula
