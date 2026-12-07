import SchubertSandwich.CompactIncidence.PolarSmoothness

/-! # Global smoothness of the incidence map

The source coordinates are fixed linear selections. Global smoothness of each polar
word and terminal phase therefore gives global smoothness of both incidence matrices.
-/

namespace CompactIncidence

open scoped Matrix.Norms.Frobenius

private theorem contDiff_selected_polarWord {n d : ℕ} (k : WithTop ℕ∞)
    (word : List (Fin (n - 1))) (r θ : Fin word.length → Fin d) :
    ContDiff ℝ k (fun x : Fin d → ℝ =>
      polarDiskWord (n := n) word (fun i => x (r i)) (fun i => x (θ i))) := by
  have hr : ContDiff ℝ k (fun x : Fin d → ℝ => fun i : Fin word.length => x (r i)) :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ (r i)
  have hθ : ContDiff ℝ k (fun x : Fin d → ℝ => fun i : Fin word.length => x (θ i)) :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ (θ i)
  exact contDiff_polarDiskWord (n := n) k word hr hθ

/-- The between-phase incidence map is smooth on every real source coordinate space. -/
theorem contDiff_incidenceMap {n : ℕ} (k : WithTop ℕ∞)
    (ρ : Matrix (Fin n) (Fin n) ℂ) (words : IncidenceWords n) :
    ContDiff ℝ k (incidenceMap ρ words) := by
  let e := occurrenceIndexEquiv words
  let q := sourceIndexEquiv words
  have h₁ := contDiff_selected_polarWord (n := n) k words.first
    (fun i => q (Sum.inl (e (Sum.inl i))))
    (fun i => q (Sum.inr (Sum.inl (e (Sum.inl i)))))
  have h₂ := contDiff_selected_polarWord (n := n) k words.second
    (fun i => q (Sum.inl (e (Sum.inr (Sum.inl i)))))
    (fun i => q (Sum.inr (Sum.inl (e (Sum.inr (Sum.inl i))))))
  have h₃ := contDiff_selected_polarWord (n := n) k words.third
    (fun i => q (Sum.inl (e (Sum.inr (Sum.inr i)))))
    (fun i => q (Sum.inr (Sum.inl (e (Sum.inr (Sum.inr i))))))
  have hD₂ : ContDiff ℝ k (fun x : Fin words.dimension → ℝ =>
      phaseDiagonal (fun i => x (q (Sum.inr (Sum.inr (Sum.inl i)))))) :=
    (contDiff_phaseDiagonal k).comp
      (contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ _)
  have hD₃ : ContDiff ℝ k (fun x : Fin words.dimension → ℝ =>
      phaseDiagonal (fun i => x (q (Sum.inr (Sum.inr (Sum.inr i)))))) :=
    (contDiff_phaseDiagonal k).comp
      (contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ _)
  exact (contDiff_matrix_mul
    (contDiff_matrix_mul (contDiff_matrix_mul contDiff_const h₁) hD₂)
      (contDiff_matrix_star h₂)).prodMk
    (contDiff_matrix_mul
      (contDiff_matrix_mul (contDiff_matrix_mul contDiff_const h₁) hD₃)
        (contDiff_matrix_star h₃))

end CompactIncidence
