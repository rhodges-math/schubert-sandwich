import SchubertSandwich.PolynomialSystems.Renegar
import Mathlib.Data.Fin.Tuple.Basic

/-! # One-block formulas over explicitly named polynomial signs -/

namespace PolynomialSystems

/-- Conjoin a sequence of stored signs. -/
def SignFormula.conjoin {atoms : ℕ} : List (Fin atoms) → SignFormula atoms
  | [] => .truth true
  | i :: is => .conj (.atom i) (.conjoin is)

/-- Disjoin a sequence of stored signs. -/
def SignFormula.disjoin {atoms : ℕ} : List (Fin atoms) → SignFormula atoms
  | [] => .truth false
  | i :: is => .disj (.atom i) (.disjoin is)

/-- A conjunction of stored signs is equivalent to each listed sign holding. -/
theorem SignFormula.conjoin_holds {atoms : ℕ} (indices : List (Fin atoms))
    (v : Fin atoms → Prop) : (SignFormula.conjoin indices).holds v ↔ ∀ i ∈ indices, v i := by
  induction indices with
  | nil => simp [SignFormula.conjoin, SignFormula.holds]
  | cons i indices ih =>
    simp only [SignFormula.conjoin, SignFormula.holds, List.forall_mem_cons, ih]

/-- The sign-conjunction syntax grows by two nodes per stored sign. -/
theorem SignFormula.conjoin_size {atoms : ℕ} (indices : List (Fin atoms)) :
    (SignFormula.conjoin indices).size = 2 * indices.length + 1 := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    simp only [SignFormula.conjoin, SignFormula.size, ih, List.length_cons]; omega

/-- Package the atom table and Boolean syntax with one existential block and a final free
variable. -/
def RealQEFormula.oneExists (k atoms : ℕ) (p : Fin atoms → MvPolynomial (Fin (k + 1)) ℤ)
    (test : Fin atoms → SignTest) (body : SignFormula atoms) : RealQEFormula where
  blocks := [(.exists', k)]
  atomCount := atoms
  polynomial := p
  sign := test
  formula := body

/-- Interpret the one-block formula by appending the free variable to its chosen tuple. -/
theorem RealQEFormula.oneExists_holds (k atoms : ℕ) (p : Fin atoms → MvPolynomial (Fin (k + 1)) ℤ)
    (test : Fin atoms → SignTest) (body : SignFormula atoms) (y : ℝ) :
    (RealQEFormula.oneExists k atoms p test body).holds y ↔
      ∃ x : Fin k → ℝ, body.holds (fun i =>
        (test i).holds (MvPolynomial.eval₂ (Int.castRingHom ℝ) (Fin.snoc x y) (p i))) := by
  unfold RealQEFormula.holds RealQEFormula.oneExists
  simp only [quantifyRealBlocks, RealQuantifier.holds, quantifiedVariableCount, Nat.add_zero,
    Fin.cast_eq_self, Fin.append_right_eq_snoc]

end PolynomialSystems
