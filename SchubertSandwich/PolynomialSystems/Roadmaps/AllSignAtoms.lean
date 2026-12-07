import SchubertSandwich.PolynomialSystems.Renegar

/-! # The conjunction of a finite list of sign atoms -/

namespace PolynomialSystems

/-- The conjunction using each sign atom once. -/
def SignFormula.conjunctionAll (n : ℕ) : SignFormula n :=
  (List.finRange n).foldr (fun i body => .conj (.atom i) body) (.truth true)

/-- The conjunction holds precisely when all of its sign atoms hold. -/
theorem SignFormula.conjunctionAll_holds (n : ℕ) (P : Fin n → Prop) :
    (SignFormula.conjunctionAll n).holds P ↔ ∀ i, P i := by
  have aux (L : List (Fin n)) :
      (L.foldr (fun i body => SignFormula.conj (.atom i) body) (.truth true)).holds P ↔
        ∀ i ∈ L, P i := by
    induction L with
    | nil => simp [SignFormula.holds]
    | cons i L ih => simp [SignFormula.holds, ih]
  simpa [SignFormula.conjunctionAll] using aux (List.finRange n)

end PolynomialSystems
