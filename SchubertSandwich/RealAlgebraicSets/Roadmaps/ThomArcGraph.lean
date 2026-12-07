import Mathlib.Basic.Sign.Basic
import SchubertSandwich.PolynomialSystems.Roadmaps.AllSignAtoms
import SchubertSandwich.RealAlgebraicSets.Roadmaps.BivariateCurveCoordinates
import SchubertSandwich.PolynomialSystems.Elimination.ThomSigns
import SchubertSandwich.RealAlgebraicSets.AlgebraicZeroSets

/-! # Curve graphs of rational Thom representations

A Thom encoding singles out the branch parameter. The graph has one
variable for that parameter and rational-coordinate equations cleared
with the common denominator.
-/

namespace RealAlgebraicSets

open Polynomial PolynomialSystems Set SignType

private def thomTest : SignType → SignTest
  | .neg => .lt
  | .zero => .eq
  | .pos => .gt

private theorem thomTest_holds (s : SignType) (x : ℝ) :
    (thomTest s).holds x ↔ sign x = s := by
  cases s <;> simp [thomTest, SignTest.holds, SignType.neg_eq_neg_one, SignType.pos_eq_one,
    sign_eq_one_iff, sign_eq_neg_one_iff]

/-- Iterating the derivative in the branch coordinate cannot raise
the degree in that coordinate. -/
theorem iterateDerivative_degree_le (p : Polynomial (Polynomial ℝ)) (j : ℕ) :
    ((derivative^[j]) p).natDegree ≤ p.natDegree := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (natDegree_derivative_le _).trans (Nat.sub_le _ _) |>.trans ih

/-- Derivatives in the branch coordinate preserve a bound on degrees
in the curve parameter. -/
theorem iterateDerivative_coefficient_degree_le (p : Polynomial (Polynomial ℝ))
    {D : ℕ} (hp : ∀ i, (p.coeff i).natDegree ≤ D) (j : ℕ) (i : ℕ) :
    ((((derivative^[j]) p).coeff i)).natDegree ≤ D := by
  induction j generalizing i with
  | zero => exact hp i
  | succ j ih =>
    rw [Function.iterate_succ_apply', coeff_derivative]
    exact natDegree_mul_le.trans (by simpa using ih (i + 1))

private theorem evalEval_iterateDerivative (p : Polynomial (Polynomial ℝ)) (t u : ℝ) (j : ℕ) :
    ((derivative^[j]) p).evalEval t u = ((derivative^[j]) (p.map (evalRingHom t))).eval u := by
  rw [← map_evalRingHom_eval, iterate_derivative_map]

private theorem thom_branch_unique (p : Polynomial (Polynomial ℝ)) {t u v : ℝ} {D : ℕ}
    (hD : p.natDegree ≤ D) (hp : p.map (evalRingHom t) ≠ 0)
    (hu : p.evalEval t u = 0) (hv : p.evalEval t v = 0)
    (hs : ∀ j : Fin (D + 1), sign (((derivative^[j.val]) p).evalEval t u) =
      sign (((derivative^[j.val]) p).evalEval t v)) : u = v := by
  let q := p.map (evalRingHom t)
  apply eq_of_roots_with_same_thom_signs q hp
    ((map_evalRingHom_eval _ _ _).trans hu) ((map_evalRingHom_eval _ _ _).trans hv)
  intro j
  have hj : j.val < D + 1 := j.isLt.trans_le (Nat.succ_le_succ (natDegree_map_le.trans hD))
  have he := hs ⟨j.val, hj⟩
  rw [evalEval_iterateDerivative, evalEval_iterateDerivative] at he
  have he' : sign (((derivative^[j.val]) q).eval u) = sign (((derivative^[j.val]) q).eval v) := he
  exact ⟨by simpa only [sign_nonneg_iff] using (Iff.of_eq (congrArg (fun s : SignType => 0 ≤
    s) he')),
    by simpa only [sign_nonpos_iff] using (Iff.of_eq (congrArg (fun s : SignType => s ≤ 0) he'))⟩

private noncomputable def curveCoordinateThomPolynomial {k : ℕ} (i : Fin k)
    (p : Polynomial (Polynomial ℝ)) : MvPolynomial (Fin (k + 1 + 1)) ℝ :=
  MvPolynomial.rename (fun j => if j = 0 then i.succ.succ else j) (bivariateCurveCoordinates k p)

private theorem eval_curveCoordinateThomPolynomial {k : ℕ} (i : Fin k)
    (p : Polynomial (Polynomial ℝ)) (t u : ℝ) (x : Fin k → ℝ) :
    MvPolynomial.eval (Fin.cons u (Fin.cons t x)) (curveCoordinateThomPolynomial i p) =
      p.evalEval t (x i) := by
  rw [curveCoordinateThomPolynomial, MvPolynomial.eval_rename]
  have h : Fin.cons u (Fin.cons t x) ∘ (fun j => if j = 0 then i.succ.succ else j) =
      Fin.cons (x i) (Fin.cons t x) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [Function.comp_apply]
    · simp only [Function.comp_apply, Fin.succ_ne_zero, ite_false, Fin.cons_succ]
  rw [h, eval_bivariateCurveCoordinates]

/-- Once the coordinate branches of one continuous path have been
selected by Thom signs, their conjunction describes the original graph.
The auxiliary coordinate is unused. -/
theorem CurvePieceGraph.of_coordinate_thom_arcs {k D : ℕ} {a b : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin k)} (p : Fin k → Polynomial (Polynomial ℝ))
    (σ : Fin k → Fin (D + 1) → SignType)
    (hpD : ∀ i, (p i).natDegree ≤ D) (hpM : ∀ i j, ((p i).coeff j).natDegree ≤ D)
    (hp : ∀ t ∈ Ioo a b, ∀ i, (p i).map (evalRingHom t) ≠ 0)
    (hroot : ∀ t ∈ Ioo a b, ∀ i, (p i).evalEval t (γ t i) = 0)
    (hsign : ∀ t ∈ Ioo a b, ∀ i (j : Fin (D + 1)),
      sign (((derivative^[j.val]) (p i)).evalEval t (γ t i)) = σ i j) :
    CurvePieceGraph (D + D) γ a b := by
  classical
  let A := Fin k × Option (Fin (D + 1))
  let n := Fintype.card A
  let e : Fin n ≃ A := (Fintype.equivFin A).symm
  let poly (i : A) := curveCoordinateThomPolynomial i.1
    (i.2.elim (p i.1) (fun j => (derivative^[j.val]) (p i.1)))
  let test (i : A) : SignTest := i.2.elim .eq (fun j => thomTest (σ i.1 j))
  refine ⟨n, poly ∘ e, test ∘ e, SignFormula.conjunctionAll n, ?_, ?_⟩
  · intro l
    have hb (i : Fin k) (P : Polynomial (Polynomial ℝ))
        (hD : P.natDegree ≤ D) (hM : ∀ j, (P.coeff j).natDegree ≤ D) :
        (curveCoordinateThomPolynomial i P).totalDegree ≤ D + D :=
      (MvPolynomial.totalDegree_rename_le _ _).trans (totalDegree_bivariateCurveCoordinates_le k
        P hD hM)
    change (poly (e l)).totalDegree ≤ _
    obtain ⟨i, j⟩ := e l
    cases j with
    | none => exact hb i (p i) (hpD i) (hpM i)
    | some j =>
      exact hb i _ ((iterateDerivative_degree_le (p i) _).trans (hpD i))
        (iterateDerivative_coefficient_degree_le (p i) (hpM i) _)
  · intro t ht y
    simp only [SignFormula.conjunctionAll_holds, Function.comp_apply]
    have htest (u : ℝ) :
        (∀ l : A, (test l).holds (MvPolynomial.eval (Fin.cons u (Fin.cons t y.ofLp)) (poly l))) ↔
        ∀ i, (p i).evalEval t (y i) = 0 ∧ ∀ j : Fin (D + 1),
          sign (((derivative^[j.val]) (p i)).evalEval t (y i)) = σ i j := by
      constructor
      · intro h i
        refine ⟨?_, fun j => ?_⟩
        · simpa only [test, poly, Option.elim, eval_curveCoordinateThomPolynomial, SignTest.holds]
            using h (i, none)
        · simpa only [test, poly, Option.elim, eval_curveCoordinateThomPolynomial, thomTest_holds]
            using h (i, some j)
      · rintro h ⟨i, j⟩
        cases j with
        | none => simpa only [test, poly, Option.elim, eval_curveCoordinateThomPolynomial,
            SignTest.holds]
            using (h i).1
        | some j => simpa only [test, poly, Option.elim, eval_curveCoordinateThomPolynomial,
            thomTest_holds]
            using (h i).2 j
    constructor
    · rintro rfl
      exact ⟨0, fun l => (htest 0).mpr (fun i => ⟨hroot t ht i, hsign t ht i⟩) (e l)⟩
    · rintro ⟨u, hu⟩
      have hy := (htest u).mp (fun l => by simpa only [e.apply_symm_apply] using hu (e.symm l))
      ext i
      exact thom_branch_unique (p i) (hpD i) (hp t ht i) (hy i).1 (hroot t ht i)
        (fun j => ((hy i).2 j).trans (hsign t ht i j).symm)

end RealAlgebraicSets
