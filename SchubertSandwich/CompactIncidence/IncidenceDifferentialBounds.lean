import SchubertSandwich.CompactIncidence.IncidenceJets
import SchubertSandwich.CompactIncidence.IncidenceSmoothness
import SchubertSandwich.CompactIncidence.CoordinateNorms

/-! # Euclidean differential bounds for the incidence matrices

The coordinate bounds of the map give first bounds with a square-root source
dimension factor and second bounds with a full source dimension factor.
-/

namespace CompactIncidence

open scoped Matrix.Norms.Frobenius

variable {n : ℕ}

/-- The first target has a global first Euclidean differential bound of `20 sqrt(d)`. -/
theorem incidenceMap.fst_euclidean_bound {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ ∈ Matrix.unitaryGroup (Fin n) ℂ) (words : IncidenceWords n)
    (x v : Fin words.dimension → ℝ) :
    ‖fderiv ℝ (fun y => (incidenceMap ρ words y).1) x v‖ ≤
      20 * Real.sqrt words.dimension * Real.sqrt (∑ i, v i ^ 2) := by
  have hbound := norm_linearMap_apply_le_euclidean
    (fderiv ℝ (fun y => (incidenceMap ρ words y).1) x).toLinearMap 20 (by norm_num)
    (incidenceMap.fst_coordinate_bound hρ words x) v
  simp only [Fintype.card_fin] at hbound
  exact hbound.trans_eq (by ring)

/-- The second target has a global first Euclidean differential bound of `20 sqrt(d)`. -/
theorem incidenceMap.snd_euclidean_bound {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ ∈ Matrix.unitaryGroup (Fin n) ℂ) (words : IncidenceWords n)
    (x v : Fin words.dimension → ℝ) :
    ‖fderiv ℝ (fun y => (incidenceMap ρ words y).2) x v‖ ≤
      20 * Real.sqrt words.dimension * Real.sqrt (∑ i, v i ^ 2) := by
  have hbound := norm_linearMap_apply_le_euclidean
    (fderiv ℝ (fun y => (incidenceMap ρ words y).2) x).toLinearMap 20 (by norm_num)
    (incidenceMap.snd_coordinate_bound hρ words x) v
  simp only [Fintype.card_fin] at hbound
  exact hbound.trans_eq (by ring)

/-- The first target has a global second Euclidean differential bound of `400 d`. -/
theorem incidenceMap.fst_second_euclidean_bound {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ ∈ Matrix.unitaryGroup (Fin n) ℂ) (words : IncidenceWords n)
    (x v w : Fin words.dimension → ℝ) :
    ‖fderiv ℝ (fderiv ℝ (fun y => (incidenceMap ρ words y).1)) x v w‖ ≤
      400 * words.dimension * Real.sqrt (∑ i, v i ^ 2) * Real.sqrt (∑ i, w i ^ 2) := by
  have hD := (((contDiff_incidenceMap 2 ρ words).fst).fderiv_right
    (m := 1) (by norm_num)).differentiable (by norm_num)
  have hcoord (i j : Fin words.dimension) :
      ‖fderiv ℝ (fderiv ℝ (fun y => (incidenceMap ρ words y).1)) x
        (Pi.single i 1) (Pi.single j 1)‖ ≤ 400 := by
    have heq := RationalRotations.fderiv_eval_const_apply (hD x)
      (Pi.single j 1) (Pi.single i 1)
    exact (congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => ‖M‖) heq).symm.trans_le
      (incidenceMap.fst_second_coordinate_bound hρ words x j i)
  have hbound := norm_bilinearMap_apply_le_euclidean
    (fderiv ℝ (fderiv ℝ (fun y => (incidenceMap ρ words y).1)) x)
    400 (by norm_num) hcoord v w
  convert hbound using 1
  simp only [Fintype.card_fin]

/-- The second target has a global second Euclidean differential bound of `400 d`. -/
theorem incidenceMap.snd_second_euclidean_bound {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ ∈ Matrix.unitaryGroup (Fin n) ℂ) (words : IncidenceWords n)
    (x v w : Fin words.dimension → ℝ) :
    ‖fderiv ℝ (fderiv ℝ (fun y => (incidenceMap ρ words y).2)) x v w‖ ≤
      400 * words.dimension * Real.sqrt (∑ i, v i ^ 2) * Real.sqrt (∑ i, w i ^ 2) := by
  have hD := (((contDiff_incidenceMap 2 ρ words).snd).fderiv_right
    (m := 1) (by norm_num)).differentiable (by norm_num)
  have hcoord (i j : Fin words.dimension) :
      ‖fderiv ℝ (fderiv ℝ (fun y => (incidenceMap ρ words y).2)) x
        (Pi.single i 1) (Pi.single j 1)‖ ≤ 400 := by
    have heq := RationalRotations.fderiv_eval_const_apply (hD x)
      (Pi.single j 1) (Pi.single i 1)
    exact (congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => ‖M‖) heq).symm.trans_le
      (incidenceMap.snd_second_coordinate_bound hρ words x j i)
  have hbound := norm_bilinearMap_apply_le_euclidean
    (fderiv ℝ (fderiv ℝ (fun y => (incidenceMap ρ words y).2)) x)
    400 (by norm_num) hcoord v w
  convert hbound using 1
  simp only [Fintype.card_fin]

end CompactIncidence
