import SchubertSandwich.CompactIncidence.SupportedJets
import SchubertSandwich.CompactIncidence.Embedding
import SchubertSandwich.CompactIncidence.PolarHessianBounds
import SchubertSandwich.RationalRotations.JetLinear

/-! # Supported jets of embedded polar rotations

A polar rotation uses two distinct source coordinates. Its block embedding preserves
the Frobenius norms of the first and second derivative arrays.
-/

noncomputable section

namespace CompactIncidence

open RationalRotations
open scoped Matrix.Norms.Frobenius

variable {ι : Type*} {n : ℕ}

/-- Select an ordered pair of real source coordinates as a continuous linear map. -/
def coordinatePairCLM (a b : ι) : (ι → ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.proj a).prod (ContinuousLinearMap.proj b)

/-- Coordinate selection evaluates to the specified two entries. -/
theorem coordinatePairCLM_apply (a b : ι) (x : ι → ℝ) :
    coordinatePairCLM a b x = (x a, x b) := rfl

variable [DecidableEq ι]

/-- A standard source direction selects zero or one in either chosen coordinate. -/
theorem coordinatePairCLM_single (a b i : ι) :
    coordinatePairCLM a b (Pi.single i 1) =
      (if a = i then 1 else 0, if b = i then 1 else 0) := by
  simp [coordinatePairCLM_apply, Pi.single_apply]

private theorem coordinatePair_direction_le_one (a b i : ι) (hab : a ≠ b) :
    Real.sqrt ((coordinatePairCLM a b (Pi.single i 1)).1 ^ 2 +
      (coordinatePairCLM a b (Pi.single i 1)).2 ^ 2) ≤ 1 := by
  rw [coordinatePairCLM_single]
  by_cases ha : a = i
  · subst i
    simp [Ne.symm hab]
  · by_cases hb : b = i <;> simp [ha, hb]

private theorem coordinatePair_direction_zero (a b i : ι) (hi : i ∉ ({a, b} : Finset ι)) :
    coordinatePairCLM a b (Pi.single i 1) = 0 := by
  have ha : a ≠ i := by intro h; subst i; simp at hi
  have hb : b ≠ i := by intro h; subst i; simp at hi
  simp [coordinatePairCLM_single, ha, hb]

variable [Fintype ι]

/-- The supported jet of a polar rotation inserted into a coordinate block. -/
def polarFactor (e : Fin 2 ↪ Fin n) (a b : ι) (hab : a ≠ b) (x : ι → ℝ) :
    UnitaryFactor ι n where
  jet :=
    { value := blockEmbed e (polarMap (coordinatePairCLM a b x))
      first i := blockInsertion e (fderiv ℝ polarMap (coordinatePairCLM a b x)
        (coordinatePairCLM a b (Pi.single i 1)))
      second i j := blockInsertion e
        (fderiv ℝ (fun p => fderiv ℝ polarMap p
          (coordinatePairCLM a b (Pi.single i 1))) (coordinatePairCLM a b x)
          (coordinatePairCLM a b (Pi.single j 1))) }
  support := {a, b}
  value_unitary := blockEmbed_mem_unitaryGroup e
    (polarRotation_mem_unitaryGroup _ _)
  first_zero i hi := by
    dsimp only
    rw [coordinatePair_direction_zero a b i hi, map_zero, map_zero]
  second_zero i j hij := by
    dsimp only
    rcases hij with hi | hj
    · rw [coordinatePair_direction_zero a b i hi]
      simp only [map_zero, fderiv_const_apply, zero_apply]
    · rw [coordinatePair_direction_zero a b j hj, map_zero, map_zero]
  first_norm_le i := by
    rw [norm_blockInsertion]
    exact (norm_fderiv_polarMap_apply_le _ _).trans
      (by nlinarith [coordinatePair_direction_le_one a b i hab])
  second_norm_le i j := by
    rw [norm_blockInsertion]
    have hi := coordinatePair_direction_le_one a b i hab
    have hj := coordinatePair_direction_le_one a b j hab
    have hprod := mul_le_mul hi hj (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    exact (norm_fderiv_fderiv_polarMap_apply_le _ _ _).trans (by nlinarith)

/-- The polar factor's recorded jet is the derivative jet of the exact embedded rotation. -/
theorem polarFactor_jet_eq_secondJet (e : Fin 2 ↪ Fin n) (a b : ι) (hab : a ≠ b)
    (x : ι → ℝ) :
    (polarFactor e a b hab x).jet = secondJet (fun i => Pi.single i 1)
      (fun y => blockEmbed e (polarMap (coordinatePairCLM a b y))) x := by
  have hf : ContDiff ℝ 2 (fun y => polarMap (coordinatePairCLM a b y)) :=
    (contDiff_polarMap 2).comp (coordinatePairCLM a b).contDiff
  have hfun : (fun y => blockEmbed e (polarMap (coordinatePairCLM a b y))) =
      fun y => blockInsertionCLM e (polarMap (coordinatePairCLM a b y)) + blockEmbed e 0 := by
    funext y
    exact blockEmbed_eq_insertion_add e _
  have hlinear := secondJet_linear_comp (fun i => Pi.single i 1) (blockInsertionCLM e)
    (f := fun y => polarMap (coordinatePairCLM a b y))
    (hf.differentiable (by norm_num))
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have hsource := secondJet_comp_linear (fun i => Pi.single i 1) (coordinatePairCLM a b)
    (f := polarMap) ((contDiff_polarMap 2).differentiable (by norm_num))
    (((contDiff_polarMap 2).fderiv_right (m := 1) (by norm_num)).differentiable
      (by norm_num)) x
  have hcompose := hlinear.trans
    (congrArg (fun J : SecondJet ι (Matrix (Fin 2) (Fin 2) ℂ) =>
      J.map (blockInsertionCLM e)) hsource)
  rw [hfun, secondJet_add_const]
  apply SecondJet.ext
  · exact blockEmbed_eq_insertion_add e _
  · intro i
    exact (congrArg (fun J => J.first i) hcompose).symm
  · intro i j
    exact (congrArg (fun J => J.second i j) hcompose).symm

end CompactIncidence
