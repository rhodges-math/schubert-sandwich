import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Schedule.Mathematics
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Indexing

/-! # Identify the physical stationarity polynomial with the nested coefficient model -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial Matrix
open scoped Classical

variable {n b m slots : ℕ}

/-- Slot zero is the objective. Each other slot represents a single first-occurrence test. -/
noncomputable def stationaritySlotActive
    (rows : Fin slots → Option (LiftedSignTest (Fin m))) (i : ℕ) : Bool :=
  if i = 0 then true else if h : i - 1 < slots then decide (firstActiveRow rows ⟨i - 1,
    h⟩) else false

/-- The circuit's slot flag agrees with the activity predicate on finite stationarity rows. -/
theorem stationaritySlotActive_fin (rows : Fin slots → Option (LiftedSignTest (Fin m)))
    (i : Fin (slots + 1)) : stationaritySlotActive rows i.val = flatStationarityActive rows i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have ha : activeGradientSlot rows ((_root_.finSuccEquiv slots) 0) := trivial
    simp only [stationaritySlotActive, Fin.val_zero, ite_true, flatStationarityActive,
      decide_eq_true ha]
  · simp only [stationaritySlotActive, Fin.val_succ, Nat.succ_ne_zero, ite_false,
    Nat.add_sub_cancel,
      dite_eq_left j.isLt, flatStationarityActive, finSuccEquiv_succ, activeGradientSlot,
        Option.elim]

private theorem firstSpatial_eq (h : 1 + n ≤ n + b + 1) (j : Fin n) :
    stationaritySpatialCoordinate 1 h j = stationarityVariableOrder n b (.inl j) := by
  apply Fin.ext
  change 1 + j.val = j.val + 1
  omega

private abbrev Coeff (b : ℕ) := Polynomial (MvPolynomial (Fin b) ℤ)

/-- The scheduled row Gram construction gives the finite stationarity Gram matrix. -/
theorem stationarityRowsGram_matches (h : 1 + n ≤ n + b + 1)
    (f : MvPolynomial (Fin n) (Coeff b))
    (g : LiftedSignTest (Fin m) → MvPolynomial (Fin n) (Coeff b))
    (rows : Fin slots → Option (LiftedSignTest (Fin m))) :
    stationarityRowsGram 1 h (stationaritySlotActive rows) (flatStationarityRow f g rows) =
      flatStationarityGramFin f g rows := by
  apply Matrix.ext
  intro i j
  simp only [stationarityRowsGram, gradientGramEntry, stationarityRowsGradient,
    flatStationarityGramFin,
    Matrix.of_apply, firstSpatial_eq, stationaritySlotActive_fin]

/-- The circuit stages form the flattening of the padded stationarity polynomial. -/
theorem stationarityRowsPolynomial_matches (h : 1 + n ≤ n + b + 1)
    (f : MvPolynomial (Fin n) (Coeff b))
    (g : LiftedSignTest (Fin m) → MvPolynomial (Fin n) (Coeff b))
    (rows : Fin slots → Option (LiftedSignTest (Fin m))) :
    stationarityRowsPolynomial 1 h (stationaritySlotActive rows) (flatStationarityRow f g rows) =
      flattenStationarity n b (paddedStationarityPolynomial f g rows) := by
  rw [stationarityRowsPolynomial, stationarityRowsGram_matches,
    flatten_paddedStationarityPolynomial_fin]
  rfl

end RelativizedClasses
