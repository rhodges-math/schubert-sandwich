import SchubertSandwich.PolynomialSystems.Roadmaps.GoodPowerFiberCriticalPoints
import SchubertSandwich.PolynomialSystems.Roadmaps.RectangularMinors
import Mathlib.Data.Set.Card.Arithmetic

/-! # Counting critical fibers of families of active constraints -/

namespace PolynomialSystems

open MvPolynomial Matrix Set Finset

variable {K I : Type*} [Field K] [CharZero K] [Fintype I] {l k : ℕ}

private def heightAndConstraints {m : ℕ} (e : Fin m ↪ I) : Fin (m + 1) ↪ Option I where
  toFun := Fin.cons none (some ∘ e)
  inj' := by
    intro i j
    refine Fin.cases ?_ (fun r => ?_) i
    · refine Fin.cases (fun _ => rfl) (fun _ h => ?_) j
      simp at h
    · refine Fin.cases (fun h => ?_) (fun s h => ?_) j
      · simp at h
      · exact congrArg Fin.succ (e.injective (Option.some.inj h))

end PolynomialSystems
