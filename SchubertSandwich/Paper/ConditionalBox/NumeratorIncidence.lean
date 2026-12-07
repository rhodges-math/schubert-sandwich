import SchubertSandwich.Paper.ConditionalBox.NumeratorFactors

/-! # The two incidence matrix numerators on the full signed box -/

noncomputable section

namespace Sandwich

open CompactIncidence Schubert.FinPermutation

local notation "d[" n "]" => (2 * (n * n))

/-- Each matrix product uses disjoint radial, angular and terminal phase
coordinates. Clearing their denominators and padding unused factors gives
the same full denominator for both incidence matrices. -/
def targetBoxMatrixNumerators {n : ℕ} (negative : Fin d[n] → Bool)
    (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v) :
    let s := (Finset.univ : Finset (Fin d[n]))
    let M x := schubertIncidence u v w bal (targetBoxLift negative x)
    BoxMatrixNumerator s (fun x => (M x).1) × BoxMatrixNumerator s (fun x => (M x).2) := by
  intro s M
  let W := schubertWords u v w
  let E := targetBoxSourceEmbedding u v w bal
  let first := firstOccurrenceEmbedding W
  let second := secondOccurrenceEmbedding W
  let third := thirdOccurrenceEmbedding W
  let phase₂ := secondPhaseEmbedding W
  let phase₃ := thirdPhaseEmbedding W
  let support {m : ℕ} (o : Fin m ↪ Fin W.size) :=
    Finset.univ.map ((rotationCoordinateEmbedding W o).trans E)
  let T₂ := Finset.univ.map (phase₂.trans E)
  let T₃ := Finset.univ.map (phase₃.trans E)
  let V₁ := targetBoxLiftedWordNumerator negative u v w bal W.first first
  let V₂ := targetBoxLiftedWordNumerator negative u v w bal W.second second
  let V₃ := targetBoxLiftedWordNumerator negative u v w bal W.third third
  let D₂ := targetBoxLiftedPhaseNumerator negative u v w bal phase₂
    (fun i => ⟨.inr (.inl i), rfl⟩)
  let D₃ := targetBoxLiftedPhaseNumerator negative u v w bal phase₃
    (fun i => ⟨.inr (.inr i), rfl⟩)
  have h₁₂ : Disjoint (support first) (support second) :=
    targetBoxMappedSupports_disjoint _ _ E
      (disjoint_rotationCoordinateEmbedding W first second (first_second_occurrence_ne W))
  have h₁₃ : Disjoint (support first) (support third) :=
    targetBoxMappedSupports_disjoint _ _ E
      (disjoint_rotationCoordinateEmbedding W first third (first_third_occurrence_ne W))
  have h₂ {m : ℕ} (o : Fin m ↪ Fin W.size) : Disjoint (support o) T₂ :=
    targetBoxMappedSupports_disjoint _ _ E (disjoint_rotation_secondPhase W o)
  have h₃ {m : ℕ} (o : Fin m ↪ Fin W.size) : Disjoint (support o) T₃ :=
    targetBoxMappedSupports_disjoint _ _ E (disjoint_rotation_thirdPhase W o)
  let ρ := BoxMatrixNumerator.constant (d := d[n]) (incidenceRho u)
  let A := ρ.mul V₁ (by simp)
  let B₂ := A.mul D₂ (by simpa only [Finset.empty_union] using h₂ first)
  let B₃ := A.mul D₃ (by simpa only [Finset.empty_union] using h₃ first)
  let P₂ := B₂.mul V₂.adjoint (by
    rw [Finset.empty_union, Finset.disjoint_union_left]
    exact ⟨h₁₂, (h₂ second).symm⟩)
  let P₃ := B₃.mul V₃.adjoint (by
    rw [Finset.empty_union, Finset.disjoint_union_left]
    exact ⟨h₁₃, (h₃ third).symm⟩)
  exact ⟨P₂.extend (Finset.subset_univ _), P₃.extend (Finset.subset_univ _)⟩

end Sandwich
