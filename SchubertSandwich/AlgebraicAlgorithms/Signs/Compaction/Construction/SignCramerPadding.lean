import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Construction.MomentCompression

/-! # Cramer flags with a uniform matrix capacity for different table lengths -/

namespace PolynomialSystems.MatrixPadding

variable {R : Type*} [CommRing R]

private theorem cramer_identityPad_inactive {m capacity : ℕ} (h : m ≤ capacity)
    (A : Matrix (Fin m) (Fin m) R) (b : Fin m → R) (j : Fin capacity) (hj : ¬ j.val < m) :
    (identityPad h A).cramer (identityPadColumn h b) j = 0 := by
  rw [Matrix.cramer_apply]
  apply Matrix.det_eq_zero_of_row_eq_zero j
  intro k
  by_cases he : k = j
  · subst k
    rw [Matrix.updateCol_self, identityPadColumn, dite_eq_right hj]
  · rw [Matrix.updateCol_ne he, identityPad, dite_eq_right hj]
    by_cases hk : k.val < m
    · rw [ite_eq_left hk]
    · rw [ite_eq_right hk, ite_eq_right (Ne.symm he)]

/-- Successive identity paddings agree with padding directly to the final capacity. -/
theorem identityPad_identityPad {m capacity slots : ℕ} (h : m ≤ capacity)
    (h' : capacity ≤ slots) (A : Matrix (Fin m) (Fin m) R) :
    identityPad h' (identityPad h A) = identityPad (h.trans h') A := by
  ext i j
  by_cases hi : i.val < m <;> by_cases hj : j.val < m
  · simp only [identityPad, hi, hj, hi.trans_le h, hj.trans_le h, dite_true, ite_true]
  · by_cases hk : j.val < capacity <;>
      simp [identityPad, hi, hj, hi.trans_le h, hk]
  · by_cases hk : i.val < capacity <;>
      simp [identityPad, hi, hj, hj.trans_le h, hk]
  · have he (hi' : i.val < capacity) (hj' : j.val < capacity) :
        (⟨i.val, hi'⟩ : Fin capacity) = ⟨j.val, hj'⟩ ↔ i = j := by
      simp only [Fin.ext_iff]
    by_cases hi' : i.val < capacity <;> by_cases hj' : j.val < capacity
    · simp only [identityPad, hi', hj', hi, hj, dite_true, dite_false, ite_false, he]
    · have hn : i ≠ j := fun e => hj' (e ▸ hi')
      simp only [identityPad, hi', hj', hi, hj, dite_true, dite_false, ite_false, hn]
    · have hn : i ≠ j := fun e => hi' (e.symm ▸ hj')
      simp only [identityPad, hi', hj', hi, hj, dite_true, dite_false, ite_true, ite_false, hn]
    · simp only [identityPad, hi', hj', hi, hj, dite_false, ite_false]

end PolynomialSystems.MatrixPadding

namespace RelativizedClasses

open Matrix PolynomialSystems Polynomial

end RelativizedClasses
