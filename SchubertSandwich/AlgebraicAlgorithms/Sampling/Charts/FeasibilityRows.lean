import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.FlattenLiftedFiber
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.StationarityPencil
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Indexing
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.DeformBank.Sampling

/-! # The physical objective and feasibility rows of a sampling shape -/

namespace PolynomialSystems

open MvPolynomial
open scoped Classical

variable {n b m d w : ℕ}

private theorem flattenFiber_moment (d : ℕ) (a : ℤ) :
    flattenFiber n b (diagonalMomentConstraint d (C (σ := Fin b) a)) =
      rename (Fin.castAdd b) (diagonalMomentConstraint d a : MvPolynomial (Fin n) ℤ) := by
  simp only [diagonalMomentConstraint, map_add, map_one, map_sum, map_mul, map_pow, rename_X,
    rename_C,
    flattenFiber_X]
  apply congrArg (fun x : MvPolynomial (Fin (n + b)) ℤ => 1 + x)
  apply Finset.sum_congr rfl
  intro j _
  rw [flattenFiber_C_C]

private theorem flattenFiber_liftedMoment (d : ℕ) (a : ℤ) :
    flattenFiber (n + 1) b (diagonalMomentConstraint d (C (σ := Fin b) a)) =
      rename (Fin.cast (by omega : n + b + 1 = n + 1 + b))
        (spatialMomentConstraint (n := n) (k := n + b) (Nat.le_add_right n b) d a) := by
  rw [flattenFiber_moment, spatialMomentConstraint, rename_rename]
  congr 1

private theorem flatPolynomialLine_cast {x y : ℕ} (h : x = y) (p r : MvPolynomial (Fin x) ℤ) :
    flatPolynomialLine (rename (Fin.cast h) p) (rename (Fin.cast h) r) =
      rename (Fin.cast (congrArg (· + 1) h)) (flatPolynomialLine p r) := by
  subst y
  change flatPolynomialLine (rename id p) (rename id r) = rename id (flatPolynomialLine p r)
  simp only [rename_id_apply]

variable (e : Fin w ≃ Fin n ⊕ Fin b) (g : Fin m → MvPolynomial (Fin w) ℤ)

/-- The storage order places all fiber variables before the original base variables. -/
noncomputable abbrev samplingFiberPolynomial (i : Fin m) : MvPolynomial (Fin (n + b)) ℤ :=
  rename (finSumFinEquiv ∘ e) (g i)

private theorem flattenFeasibilityLine (j : LiftedSignTest (Fin m)) :
    flattenStationarity (n + 1) b
      (samplingFeasibilityLine (d := d) (fun i => splitBlockPolynomial e (g i)) j) =
      rename (Fin.cast (by omega : n + b + 2 = n + 1 + b + 1))
        (flatPolynomialLine (finiteLiftedSignTest (samplingFiberPolynomial e g) j)
          (spatialMomentConstraint (Nat.le_add_right n b) d (samplingRowValue (some j) : ℤ))) := by
  rw [samplingFeasibilityLine, flattenStationarity_polynomialLine,
    flattenFiber_finiteLiftedSignTest]
  have hv : (samplingRowValue (some j) : MvPolynomial (Fin b) ℤ) =
      C (samplingRowValue (some j) : ℤ) := (map_natCast (C (σ := Fin b)) _).symm
  rw [hv, flattenFiber_liftedMoment]
  simp_rw [flattenFiber_splitBlockPolynomial]
  exact flatPolynomialLine_cast _ _ _

/-- Every non-objective physical row is the matching nested feasibility line, including inactive
zero rows. -/
theorem flatSamplingFeasibilityRow (s : SamplingShape m n d) (i : Fin (n + 1)) :
    flatStationarityRow (samplingObjectiveLine (K := MvPolynomial (Fin b) ℤ) n d m)
      (samplingFeasibilityLine (d := d) (fun j => splitBlockPolynomial e (g j))) s.rows i.succ =
      rename (Fin.cast (by omega : n + b + 2 = n + 1 + b + 1))
        (samplingDeformationPolynomial (Nat.le_add_right n b) (samplingFiberPolynomial e g)
          s i) := by
  rw [flatStationarityRow_succ, indexedGradientRow, samplingDeformationPolynomial]
  by_cases hi : firstActiveRow s.rows i
  · obtain ⟨j, hj⟩ := hi.1
    rw [ite_eq_left (show activeGradientSlot s.rows (some i) from hi), ite_eq_left hi,
      samplingLiftActivePolynomial, ite_eq_left hi]
    change flattenStationarity (n + 1) b ((s.rows i).elim 0 _) = _
    rw [hj]
    exact flattenFeasibilityLine e g j
  · rw [ite_eq_right (show ¬ activeGradientSlot s.rows (some i) from hi), ite_eq_right hi,
    map_zero, map_zero]

/-- The objective is a constant line of the same diagonal-moment family. -/
theorem flatSamplingObjectiveRow (s : SamplingShape m n d) :
    flatStationarityRow (samplingObjectiveLine (K := MvPolynomial (Fin b) ℤ) n d m)
      (samplingFeasibilityLine (d := d) (fun j => splitBlockPolynomial e (g j))) s.rows 0 =
      rename (Fin.cast (by omega : n + b + 2 = n + 1 + b + 1))
        (rename Fin.succ (spatialMomentConstraint (Nat.le_add_right n b) d (1 : ℤ))) := by
  rw [flatStationarityRow_zero, samplingObjectiveLine, flattenStationarity_map_C]
  simp only [samplingRowValue, Nat.cast_one, ← (map_one (C (σ := Fin b) (R := ℤ)))]
  rw [flattenFiber_liftedMoment, rename_rename, rename_rename]
  congr 1

end PolynomialSystems
