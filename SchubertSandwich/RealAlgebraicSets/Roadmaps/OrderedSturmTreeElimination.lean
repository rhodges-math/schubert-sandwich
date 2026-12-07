import SchubertSandwich.PolynomialSystems.Roadmaps.OrderedSturmPolynomialSyntax
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmExistential

/-! # Eliminating one variable from polynomial sign formulas -/
namespace PolynomialSystems

open MvPolynomial

namespace SignFormula

/-- Reindex the atoms of a finite Boolean expression. -/
def reindex {a b : ℕ} (index : Fin a → Fin b) : SignFormula a → SignFormula b
  | .truth v => .truth v
  | .atom j => .atom (index j)
  | .neg f => .neg (reindex index f)
  | .conj f g => .conj (reindex index f) (reindex index g)
  | .disj f g => .disj (reindex index f) (reindex index g)

/-- Reindexing agrees with precomposing the assignment of atom values. -/
@[simp] theorem holds_reindex {a b : ℕ} (index : Fin a → Fin b)
    (formula : SignFormula a) (P : Fin b → Prop) :
    (formula.reindex index).holds P ↔ formula.holds (P ∘ index) := by
  induction formula <;> simp [reindex, holds, *]

end SignFormula

/-- A sign tree written as reusable atoms and a finite Boolean expression. -/
structure FiniteSignPresentation (n : ℕ) where
  /-- Number of atomic sign tests. -/
  atoms : ℕ
  /-- Integer polynomial tested at each atom. -/
  polynomial : Fin atoms → MvPolynomial (Fin n) ℤ
  /-- The comparison to zero at each atom. -/
  test : Fin atoms → SignTest
  /-- Boolean formula over the atoms. -/
  body : SignFormula atoms

namespace FiniteSignPresentation

variable {n : ℕ}

/-- Interpret the presentation in an ordered field. -/
def holds {K : Type*} [Field K] [LinearOrder K]
    (p : FiniteSignPresentation n) (x : Fin n → K) : Prop :=
  p.body.holds fun i => signTestInField (p.test i) (eval₂ (Int.castRingHom K) x (p.polynomial i))

private def combine (conjunction : Bool) (p q : FiniteSignPresentation n) : FiniteSignPresentation n
    :=
  let left := p.body.reindex (Fin.castAdd q.atoms)
  let right := q.body.reindex (Fin.natAdd p.atoms)
  ⟨p.atoms + q.atoms, Fin.addCases p.polynomial q.polynomial, Fin.addCases p.test q.test,
    if conjunction then .conj left right else .disj left right⟩

private theorem holds_combine {K : Type*} [Field K] [LinearOrder K]
    (conjunction : Bool) (p q : FiniteSignPresentation n) (x : Fin n → K) :
    (combine conjunction p q).holds x ↔
      if conjunction then p.holds x ∧ q.holds x else p.holds x ∨ q.holds x := by
  cases conjunction <;> simp [combine, holds, SignFormula.holds, Function.comp_def]

end FiniteSignPresentation

/-- Collect the atoms of a polynomial sign tree into a finite presentation. -/
def PolynomialSignTree.present {n : ℕ} : PolynomialSignTree n → FiniteSignPresentation n
  | .truth value => ⟨0, Fin.elim0, Fin.elim0, .truth value⟩
  | .test comparison p => ⟨1, fun _ => p, fun _ => comparison, .atom 0⟩
  | .neg f => let a := f.present; { a with body := .neg a.body }
  | .conj f g => FiniteSignPresentation.combine true f.present g.present
  | .disj f g => FiniteSignPresentation.combine false f.present g.present

/-- The finite presentation describes the original tree. -/
theorem PolynomialSignTree.present_holds {K : Type*} [Field K] [LinearOrder K]
    {n : ℕ} (f : PolynomialSignTree n) (x : Fin n → K) :
    f.present.holds x ↔ f.holds x := by
  induction f with
  | truth v => rfl
  | test test p => rfl
  | neg f ih => exact not_congr ih
  | conj f g hf hg =>
    exact (FiniteSignPresentation.holds_combine true f.present g.present x).trans (and_congr hf hg)
  | disj f g hf hg =>
    exact (FiniteSignPresentation.holds_combine false f.present g.present x).trans (or_congr hf hg)

private noncomputable def eliminationDegree {n : ℕ} (p : FiniteSignPresentation (n + 1)) : ℕ :=
  Finset.univ.sup fun i => (finSuccEquiv ℤ n (p.polynomial i)).natDegree

/-- Eliminate the first variable of an existential polynomial sign tree. -/
noncomputable def PolynomialSignTree.eliminateExists {n : ℕ}
    (f : PolynomialSignTree (n + 1)) : PolynomialSignTree n :=
  let p := f.present
  eliminateUnivariate
    (fun i => CoefficientProgram.splitFirstVariable (D := eliminationDegree p) (p.polynomial i))
    p.test p.body

/-- The constructed sign tree describes exactly the existential projection. -/
theorem PolynomialSignTree.eliminateExists_holds {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] (hK : RealAlgebraicSets.HasQuadraticFactors K)
    {n : ℕ} (f : PolynomialSignTree (n + 1)) (x : Fin n → K) :
    f.eliminateExists.holds x ↔ ∃ t : K, f.holds (Fin.cons t x) := by
  let p := f.present
  let polys (i : Fin p.atoms) :=
    CoefficientProgram.splitFirstVariable (D := eliminationDegree p) (p.polynomial i)
  have hdegree (i : Fin p.atoms) : (finSuccEquiv ℤ n (p.polynomial i)).natDegree ≤
    eliminationDegree p :=
    Finset.le_sup (f := fun j : Fin p.atoms => (finSuccEquiv ℤ n (p.polynomial j)).natDegree)
      (Finset.mem_univ i)
  have hcoeff (i : Fin p.atoms) (t : K) :
      ((polys i).polynomial x).eval t = eval₂ (Int.castRingHom K) (Fin.cons t x) (p.polynomial i) :=
    CoefficientProgram.splitFirstVariable_eval (p.polynomial i) (hdegree i) x t
  change (eliminateUnivariate polys p.test p.body).holds x ↔ _
  rw [eliminateUnivariate_holds hK]
  apply exists_congr
  intro t
  rw [← f.present_holds (Fin.cons t x)]
  simp only [FiniteSignPresentation.holds, hcoeff]
  rfl

end PolynomialSystems
