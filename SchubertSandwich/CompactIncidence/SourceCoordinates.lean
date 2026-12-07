import SchubertSandwich.CompactIncidence.IncidenceMap

/-! # Coordinate embeddings for the incidence source

The three words and two terminal diagonals occupy disjoint blocks of the prescribed
source indexing. These embeddings retain that indexing when words are treated as factors.
-/

namespace CompactIncidence

variable {n m k : ℕ}

/-- The first word's occurrences in the complete rotation list. -/
def firstOccurrenceEmbedding (words : IncidenceWords n) : Fin words.first.length ↪
    Fin words.size :=
  Function.Embedding.inl.trans (occurrenceIndexEquiv words).toEmbedding

/-- The second word's occurrences in the complete rotation list. -/
def secondOccurrenceEmbedding (words : IncidenceWords n) : Fin words.second.length ↪
    Fin words.size :=
  Function.Embedding.inl.trans
    (Function.Embedding.inr.trans (occurrenceIndexEquiv words).toEmbedding)

/-- The third word's occurrences in the complete rotation list. -/
def thirdOccurrenceEmbedding (words : IncidenceWords n) : Fin words.third.length ↪
    Fin words.size :=
  Function.Embedding.inr.trans
    (Function.Embedding.inr.trans (occurrenceIndexEquiv words).toEmbedding)

/-- The first occurrence block starts at natural coordinate zero. -/
theorem firstOccurrenceEmbedding_val (words : IncidenceWords n) (i : Fin words.first.length) :
    (firstOccurrenceEmbedding words i).val = i.val := rfl

/-- The second occurrence block follows the first word. -/
theorem secondOccurrenceEmbedding_val (words : IncidenceWords n) (i : Fin words.second.length) :
    (secondOccurrenceEmbedding words i).val = words.first.length + i.val := rfl

/-- The third occurrence block follows the first two words. -/
theorem thirdOccurrenceEmbedding_val (words : IncidenceWords n) (i : Fin words.third.length) :
    (thirdOccurrenceEmbedding words i).val = words.first.length + (words.second.length + i.val) :=
  rfl

/-- An occurrence in the first word differs from every occurrence in the second. -/
theorem first_second_occurrence_ne (words : IncidenceWords n)
    (i : Fin words.first.length) (j : Fin words.second.length) :
    firstOccurrenceEmbedding words i ≠ secondOccurrenceEmbedding words j := by
  intro h
  change occurrenceIndexEquiv words (Sum.inl i) =
    occurrenceIndexEquiv words (Sum.inr (Sum.inl j)) at h
  cases (occurrenceIndexEquiv words).injective h

/-- An occurrence in the first word differs from every occurrence in the third. -/
theorem first_third_occurrence_ne (words : IncidenceWords n)
    (i : Fin words.first.length) (j : Fin words.third.length) :
    firstOccurrenceEmbedding words i ≠ thirdOccurrenceEmbedding words j := by
  intro h
  change occurrenceIndexEquiv words (Sum.inl i) =
    occurrenceIndexEquiv words (Sum.inr (Sum.inr j)) at h
  cases (occurrenceIndexEquiv words).injective h


/-- Selected occurrences give distinct radial and angular coordinates in the full source. -/
def rotationCoordinateEmbedding (words : IncidenceWords n) (o : Fin m ↪ Fin words.size) :
    (Fin m ⊕ Fin m) ↪ Fin words.dimension where
  toFun i := sourceIndexEquiv words (match i with
    | Sum.inl j => Sum.inl (o j)
    | Sum.inr j => Sum.inr (Sum.inl (o j)))
  inj' := by
    intro i j h
    have h' := (sourceIndexEquiv words).injective h
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (o.injective (Sum.inl.inj h'))
      | inr j => cases h'
    | inr i =>
      cases j with
      | inl j => cases h'
      | inr j => exact congrArg Sum.inr (o.injective (Sum.inl.inj (Sum.inr.inj h')))

/-- A radius coordinate is the natural occurrence position. -/
theorem rotationCoordinateEmbedding_inl_val (words : IncidenceWords n)
    (o : Fin m ↪ Fin words.size) (i : Fin m) :
    (rotationCoordinateEmbedding words o (Sum.inl i)).val = (o i).val := rfl

/-- A rotation angle follows the complete radius block. -/
theorem rotationCoordinateEmbedding_inr_val (words : IncidenceWords n)
    (o : Fin m ↪ Fin words.size) (i : Fin m) :
    (rotationCoordinateEmbedding words o (Sum.inr i)).val = words.size + (o i).val := rfl

/-- The second target's terminal phase block in the full source. -/
def secondPhaseEmbedding (words : IncidenceWords n) : Fin n ↪ Fin words.dimension where
  toFun i := sourceIndexEquiv words (Sum.inr (Sum.inr (Sum.inl i)))
  inj' := by
    intro i j h
    exact Sum.inl.inj (Sum.inr.inj (Sum.inr.inj ((sourceIndexEquiv words).injective h)))

/-- The third target's terminal phase block in the full source. -/
def thirdPhaseEmbedding (words : IncidenceWords n) : Fin n ↪ Fin words.dimension where
  toFun i := sourceIndexEquiv words (Sum.inr (Sum.inr (Sum.inr i)))
  inj' := by
    intro i j h
    exact Sum.inr.inj (Sum.inr.inj (Sum.inr.inj ((sourceIndexEquiv words).injective h)))

/-- The second terminal phase block follows all radii and all rotation angles. -/
theorem secondPhaseEmbedding_val (words : IncidenceWords n) (i : Fin n) :
    (secondPhaseEmbedding words i).val = words.size + (words.size + i.val) := rfl

/-- The third terminal phase block additionally follows the second terminal phase block. -/
theorem thirdPhaseEmbedding_val (words : IncidenceWords n) (i : Fin n) :
    (thirdPhaseEmbedding words i).val = words.size + (words.size + (n + i.val)) := rfl

/-- Distinct occurrence blocks give disjoint radial/angular source supports. -/
theorem disjoint_rotationCoordinateEmbedding (words : IncidenceWords n)
    (o₁ : Fin m ↪ Fin words.size) (o₂ : Fin k ↪ Fin words.size)
    (h : ∀ i j, o₁ i ≠ o₂ j) :
    Disjoint (Finset.univ.map (rotationCoordinateEmbedding words o₁))
      (Finset.univ.map (rotationCoordinateEmbedding words o₂)) := by
  apply Finset.disjoint_left.mpr
  intro t ht₁ ht₂
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp ht₁
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp ht₂
  have he := (sourceIndexEquiv words).injective (hi.trans hj.symm)
  cases i with
  | inl i =>
    cases j with
    | inl j => exact h i j (Sum.inl.inj he)
    | inr j => cases he
  | inr i =>
    cases j with
    | inl j => cases he
    | inr j => exact h i j (Sum.inl.inj (Sum.inr.inj he))

/-- Rotation coordinates are disjoint from the second terminal phase block. -/
theorem disjoint_rotation_secondPhase (words : IncidenceWords n)
    (o : Fin m ↪ Fin words.size) :
    Disjoint (Finset.univ.map (rotationCoordinateEmbedding words o))
      (Finset.univ.map (secondPhaseEmbedding words)) := by
  apply Finset.disjoint_left.mpr
  intro t ht₁ ht₂
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp ht₁
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp ht₂
  have he := (sourceIndexEquiv words).injective (hi.trans hj.symm)
  cases i with
  | inl i => cases he
  | inr i => cases Sum.inr.inj he

/-- Rotation coordinates are disjoint from the third terminal phase block. -/
theorem disjoint_rotation_thirdPhase (words : IncidenceWords n)
    (o : Fin m ↪ Fin words.size) :
    Disjoint (Finset.univ.map (rotationCoordinateEmbedding words o))
      (Finset.univ.map (thirdPhaseEmbedding words)) := by
  apply Finset.disjoint_left.mpr
  intro t ht₁ ht₂
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp ht₁
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp ht₂
  have he := (sourceIndexEquiv words).injective (hi.trans hj.symm)
  cases i with
  | inl i => cases he
  | inr i => cases Sum.inr.inj he

end CompactIncidence
