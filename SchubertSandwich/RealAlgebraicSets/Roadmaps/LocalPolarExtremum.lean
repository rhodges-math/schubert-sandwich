import SchubertSandwich.RealAlgebraicSets.Roadmaps.FieldRootPersistence
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # A coordinate extremum satisfies the polar equations -/

namespace PolynomialSystems

open MvPolynomial Matrix RealAlgebraicSets

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] {k : ℕ}

private noncomputable def variableFirst (j : Fin (k + 1)) : Equiv.Perm (Fin (k + 1)) :=
  Equiv.ofBijective (Fin.cons j j.succAbove) (by
    constructor
    · intro i l
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun _ => rfl) (fun l' h => ?_) l
        exact (j.succAbove_ne l' h.symm).elim
      · refine Fin.cases (fun h => ?_) (fun l' h => ?_) l
        · exact (j.succAbove_ne i' h).elim
        · exact congrArg Fin.succ (Fin.succAbove_right_injective h)
    · intro i
      rcases j.eq_self_or_eq_succAbove i with h | ⟨l, h⟩
      · exact ⟨0, h.symm⟩
      · exact ⟨l.succ, h.symm⟩)

private theorem variableFirst_zero (j : Fin (k + 1)) : variableFirst j 0 = j := rfl

private theorem variableFirst_succ (j : Fin (k + 1)) (i : Fin k) :
    variableFirst j i.succ = j.succAbove i := rfl

end PolynomialSystems
