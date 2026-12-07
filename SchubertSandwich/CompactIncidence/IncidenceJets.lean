import SchubertSandwich.CompactIncidence.FramedFactors
import SchubertSandwich.CompactIncidence.SourceCoordinates

/-! # Coordinate jets of the incidence map

The prescribed coordinate indexing makes each framed target a product of disjoint
supported factors. Its exact first and second coordinate derivatives are bounded by 20 and 400.
-/

noncomputable section

namespace CompactIncidence

open RationalRotations
open scoped Matrix.Norms.Frobenius

variable {n : ℕ}

/-- The supported factor describing the first incidence target. -/
def incidenceFirstFactor (ρ : Matrix (Fin n) (Fin n) ℂ)
    (hρ : ρ ∈ Matrix.unitaryGroup (Fin n) ℂ) (words : IncidenceWords n)
    (x : Fin words.dimension → ℝ) : UnitaryFactor (Fin words.dimension) n :=
  framedWordFactor ρ hρ words.first words.second
    (rotationCoordinateEmbedding words (firstOccurrenceEmbedding words))
    (rotationCoordinateEmbedding words (secondOccurrenceEmbedding words))
    (secondPhaseEmbedding words)
    (disjoint_rotationCoordinateEmbedding words _ _ (first_second_occurrence_ne words))
    (disjoint_rotation_secondPhase words _) (disjoint_rotation_secondPhase words _) x

/-- The supported factor describing the second incidence target. -/
def incidenceSecondFactor (ρ : Matrix (Fin n) (Fin n) ℂ)
    (hρ : ρ ∈ Matrix.unitaryGroup (Fin n) ℂ) (words : IncidenceWords n)
    (x : Fin words.dimension → ℝ) : UnitaryFactor (Fin words.dimension) n :=
  framedWordFactor ρ hρ words.first words.third
    (rotationCoordinateEmbedding words (firstOccurrenceEmbedding words))
    (rotationCoordinateEmbedding words (thirdOccurrenceEmbedding words))
    (thirdPhaseEmbedding words)
    (disjoint_rotationCoordinateEmbedding words _ _ (first_third_occurrence_ne words))
    (disjoint_rotation_thirdPhase words _) (disjoint_rotation_thirdPhase words _) x

/-- The first supported factor records the exact derivative jet of the first target. -/
theorem incidenceFirstFactor_jet (ρ : Matrix (Fin n) (Fin n) ℂ)
    (hρ : ρ ∈ Matrix.unitaryGroup (Fin n) ℂ) (words : IncidenceWords n)
    (x : Fin words.dimension → ℝ) :
    (incidenceFirstFactor ρ hρ words x).jet = secondJet (fun i => Pi.single i 1)
      (fun y => (incidenceMap ρ words y).1) x := by
  convert framedWordFactor_jet_eq_secondJet ρ hρ words.first words.second
    (rotationCoordinateEmbedding words (firstOccurrenceEmbedding words))
    (rotationCoordinateEmbedding words (secondOccurrenceEmbedding words))
    (secondPhaseEmbedding words)
    (disjoint_rotationCoordinateEmbedding words _ _ (first_second_occurrence_ne words))
    (disjoint_rotation_secondPhase words _) (disjoint_rotation_secondPhase words _) x using 1 <;>
    rfl

/-- The second supported factor records the exact derivative jet of the second target. -/
theorem incidenceSecondFactor_jet (ρ : Matrix (Fin n) (Fin n) ℂ)
    (hρ : ρ ∈ Matrix.unitaryGroup (Fin n) ℂ) (words : IncidenceWords n)
    (x : Fin words.dimension → ℝ) :
    (incidenceSecondFactor ρ hρ words x).jet = secondJet (fun i => Pi.single i 1)
      (fun y => (incidenceMap ρ words y).2) x := by
  convert framedWordFactor_jet_eq_secondJet ρ hρ words.first words.third
    (rotationCoordinateEmbedding words (firstOccurrenceEmbedding words))
    (rotationCoordinateEmbedding words (thirdOccurrenceEmbedding words))
    (thirdPhaseEmbedding words)
    (disjoint_rotationCoordinateEmbedding words _ _ (first_third_occurrence_ne words))
    (disjoint_rotation_thirdPhase words _) (disjoint_rotation_thirdPhase words _) x using 1 <;>
    rfl

private theorem norm_first_of_jet_eq {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : UnitaryFactor ι n) (directions : ι → E) (f : E → Matrix (Fin n) (Fin n) ℂ)
    (x : E) (h : a.jet = secondJet directions f x) (i : ι) :
    ‖fderiv ℝ f x (directions i)‖ ≤ 20 := by
  have heq := congrArg (fun J : SecondJet ι (Matrix (Fin n) (Fin n) ℂ) => ‖J.first i‖) h
  exact heq.symm.trans_le (a.first_norm_le i)

private theorem norm_second_of_jet_eq {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : UnitaryFactor ι n) (directions : ι → E) (f : E → Matrix (Fin n) (Fin n) ℂ)
    (x : E) (h : a.jet = secondJet directions f x) (i j : ι) :
    ‖fderiv ℝ (fun y => fderiv ℝ f y (directions i)) x (directions j)‖ ≤ 400 := by
  have heq := congrArg (fun J : SecondJet ι (Matrix (Fin n) (Fin n) ℂ) => ‖J.second i j‖) h
  exact heq.symm.trans_le (a.second_norm_le i j)

/-- Every first coordinate derivative of the first incidence target is bounded by twenty. -/
theorem incidenceMap.fst_coordinate_bound {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ ∈ Matrix.unitaryGroup (Fin n) ℂ) (words : IncidenceWords n)
    (x : Fin words.dimension → ℝ) (i : Fin words.dimension) :
    ‖fderiv ℝ (fun y => (incidenceMap ρ words y).1) x (Pi.single i 1)‖ ≤ 20 :=
  norm_first_of_jet_eq _ _ _ x (incidenceFirstFactor_jet ρ hρ words x) i

/-- Every first coordinate derivative of the second incidence target is bounded by twenty. -/
theorem incidenceMap.snd_coordinate_bound {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ ∈ Matrix.unitaryGroup (Fin n) ℂ) (words : IncidenceWords n)
    (x : Fin words.dimension → ℝ) (i : Fin words.dimension) :
    ‖fderiv ℝ (fun y => (incidenceMap ρ words y).2) x (Pi.single i 1)‖ ≤ 20 :=
  norm_first_of_jet_eq _ _ _ x (incidenceSecondFactor_jet ρ hρ words x) i

/-- Every second coordinate derivative of the first incidence target is bounded by 400. -/
theorem incidenceMap.fst_second_coordinate_bound {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ ∈ Matrix.unitaryGroup (Fin n) ℂ) (words : IncidenceWords n)
    (x : Fin words.dimension → ℝ) (i j : Fin words.dimension) :
    ‖fderiv ℝ (fun y => fderiv ℝ (fun z => (incidenceMap ρ words z).1) y
      (Pi.single i 1)) x (Pi.single j 1)‖ ≤ 400 :=
  norm_second_of_jet_eq _ _ _ x (incidenceFirstFactor_jet ρ hρ words x) i j

/-- Every second coordinate derivative of the second incidence target is bounded by 400. -/
theorem incidenceMap.snd_second_coordinate_bound {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ ∈ Matrix.unitaryGroup (Fin n) ℂ) (words : IncidenceWords n)
    (x : Fin words.dimension → ℝ) (i j : Fin words.dimension) :
    ‖fderiv ℝ (fun y => fderiv ℝ (fun z => (incidenceMap ρ words z).2) y
      (Pi.single i 1)) x (Pi.single j 1)‖ ≤ 400 :=
  norm_second_of_jet_eq _ _ _ x (incidenceSecondFactor_jet ρ hρ words x) i j

end CompactIncidence
