import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmFormulaBlocks
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmSamplingPrograms
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedRootOrdinalFormula
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field

/-! # Continuous coefficient branches of polynomial programs -/

namespace PolynomialSystems.CoefficientProgram

open Set MvPolynomial
open scoped Classical

variable {m D : ℕ}

/-- A choice of one rational branch for each coefficient. -/
abbrev BranchIndex (P : CoefficientProgram m D) :=
  (i : Fin (D + 1)) → Fin (P i).branches.length

private noncomputable def branchAt (P : CoefficientProgram m D) (j : BranchIndex P)
    (i : Fin (D + 1)) : OrderedRationalBranch m := (P i).branches.get (j i)

/-- The common guard for a fixed choice of coefficient branches. -/
noncomputable def branchGuard (P : CoefficientProgram m D) (j : BranchIndex P) :
    OrderedPolynomialFormula m :=
  .allFin (D + 1) fun i => .quantifierFree (branchAt P j i).guard

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
private theorem guard_holds_iff (P : CoefficientProgram m D) (j : BranchIndex P) (x : Fin m → K) :
    (branchGuard P j).holds x ↔ ∀ i, (branchAt P j i).guard.holds x := by
  rw [branchGuard, OrderedPolynomialFormula.holds_allFin]
  rfl

omit [IsStrictOrderedRing K] in
/-- The finitely many coefficient guards cover every parameter vector. -/
theorem exists_branchGuard (P : CoefficientProgram m D) (x : Fin m → K) :
    ∃ j : BranchIndex P, (branchGuard P j).holds x := by
  have h (i : Fin (D + 1)) :
      ∃ j : Fin (P i).branches.length, ((P i).branches.get j).guard.holds x := by
    obtain ⟨r, hr, hg⟩ := (P i).branch_exists x
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hr
    exact ⟨j, hj.symm ▸ hg⟩
  choose j hj using h
  exact ⟨j, (guard_holds_iff P j x).mpr hj⟩

variable [TopologicalSpace K] [OrderTopology K] [IsTopologicalRing K]
  {A : Type*} [TopologicalSpace A]

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] in
private theorem continuous_intPolynomial (P : MvPolynomial (Fin m) ℤ) :
    Continuous (fun x : Fin m → K => eval₂Hom (Int.castRingHom K) x P) := by
  change Continuous (fun x : Fin m → K => eval₂ (Int.castRingHom K) x P)
  simp_rw [← eval_map]
  exact MvPolynomial.continuous_eval _

/-- Each coefficient is continuous where a fixed joint guard holds. -/
theorem continuousOn_coefficient_branch (P : CoefficientProgram m D) (j : BranchIndex P)
    (g : A → Fin m → K) {S : Set A} (hg : ContinuousOn g S)
    (hbranch : ∀ x ∈ S, (branchGuard P j).holds (g x)) (i : Fin (D + 1)) :
    ContinuousOn (fun x => (P i).eval (g x)) S := by
  let b := branchAt P j i
  have hmem : b ∈ (P i).branches := List.get_mem _ (j i)
  have hform (x : A) (hx : x ∈ S) := (P i).branch_correct (g x) hmem
    ((guard_holds_iff P j (g x)).mp (hbranch x hx) i)
  have hnum := (continuous_intPolynomial (K := K) b.numerator).comp_continuousOn hg
  have hden := (continuous_intPolynomial (K := K) b.denominator).comp_continuousOn hg
  have h := hnum.div hden (fun x hx => (hform x hx).1)
  exact h.congr (fun x hx => (hform x hx).2)

/-- With a fixed ordinate, polynomial evaluation is continuous in the
base parameter throughout any joint coefficient branch. -/
theorem continuousOn_polynomial_branch (P : CoefficientProgram m D) (j : BranchIndex P)
    (g : A → Fin m → K) {S : Set A} (hg : ContinuousOn g S)
    (hbranch : ∀ x ∈ S, (branchGuard P j).holds (g x)) (t : K) :
    ContinuousOn (fun x => (P.polynomial (g x)).eval t) S := by
  simp only [CoefficientProgram.polynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  apply continuousOn_finsetSum
  intro i _
  exact (continuousOn_coefficient_branch P j g hg hbranch i).mul continuousOn_const

end PolynomialSystems.CoefficientProgram
