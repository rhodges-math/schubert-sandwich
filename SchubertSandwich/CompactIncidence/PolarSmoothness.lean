import SchubertSandwich.CompactIncidence.MatrixSmoothness

/-! # Smooth polar words and phase diagonals

Each complex occurrence parameter is a smooth radius times a full-turn phase.
Ordered word smoothness therefore holds on every real extension of the source cube.
-/

namespace CompactIncidence

open scoped Matrix.Norms.Frobenius

/-- A polar disk word is smooth in all radii and angular lifts. -/
theorem contDiff_polarDiskWord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (k : WithTop ℕ∞) (word : List (Fin (n - 1)))
    {r θ : E → Fin word.length → ℝ} (hr : ContDiff ℝ k r) (hθ : ContDiff ℝ k θ) :
    ContDiff ℝ k (fun x => polarDiskWord (n := n) word (r x) (θ x)) := by
  have hparameter : ContDiff ℝ k (fun x : E =>
        fun i => (r x i : ℂ) * unitPhase (θ x i)) := by
    apply contDiff_pi.mpr
    intro i
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_pi.mp hr i)).mul
      ((contDiff_unitPhase k).comp (contDiff_pi.mp hθ i))
  exact (contDiff_diskWord (n := n) k word.get).comp hparameter

/-- The terminal phase diagonal is smooth in every real angular lift. -/
theorem contDiff_phaseDiagonal {n : ℕ} (k : WithTop ℕ∞) :
    ContDiff ℝ k (phaseDiagonal (n := n)) := by
  apply contDiff_matrix_iff.mpr
  intro i j
  by_cases hij : i = j
  · subst j
    change ContDiff ℝ k (fun θ : Fin n → ℝ => if i = i then unitPhase (θ i) else 0)
    simp only [ite_true]
    exact (contDiff_unitPhase k).comp (contDiff_apply ℝ ℝ i)
  · simpa only [phaseDiagonal, Matrix.diagonal_apply, hij, ite_false] using
      (contDiff_const : ContDiff ℝ k (fun _ : Fin n → ℝ => (0 : ℂ)))

end CompactIncidence
