import SchubertSandwich.CompactIncidence.RotationSmoothness

/-! # Smooth matrix operations in Frobenius coordinates

Matrix multiplication is handled through its finite entry sums and the shared scalar-entry
smoothness equivalence.
-/

namespace CompactIncidence

open scoped Matrix.Norms.Frobenius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The product of two smooth matrix families is smooth in entry coordinates. -/
theorem contDiff_matrix_mul {l m n : ℕ} {k : WithTop ℕ∞}
    {f : E → Matrix (Fin l) (Fin m) ℂ} {g : E → Matrix (Fin m) (Fin n) ℂ}
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun x => f x * g x) := by
  apply contDiff_matrix_iff.mpr
  intro i j
  change ContDiff ℝ k (fun x => ∑ a, f x i a * g x a j)
  exact ContDiff.sum fun a _ =>
    ((contDiff_matrix_iff.mp hf i a).mul (contDiff_matrix_iff.mp hg a j))

/-- The adjoint of a smooth matrix family is smooth. -/
theorem contDiff_matrix_star {n : ℕ} {k : WithTop ℕ∞}
    {f : E → Matrix (Fin n) (Fin n) ℂ} (hf : ContDiff ℝ k f) :
    ContDiff ℝ k (fun x => star (f x)) := by
  apply contDiff_matrix_iff.mpr
  intro i j
  exact Complex.conjCLE.contDiff.comp (contDiff_matrix_iff.mp hf j i)

/-- Every adjacent disk rotation is smooth for all complex parameters. -/
theorem contDiff_diskRotation {n : ℕ} (k : WithTop ℕ∞) (a : Fin (n - 1)) :
    ContDiff ℝ k (diskRotation a) :=
  (contDiff_blockEmbed (adjacentEmbedding a) k).comp (contDiff_rotationBlock k)

/-- An ordered disk word is smooth in all its complex occurrence parameters. -/
theorem contDiff_diskWord {n m : ℕ} (k : WithTop ℕ∞) (word : Fin m → Fin (n - 1)) :
    ContDiff ℝ k (diskWord word) := by
  induction m with
  | zero =>
    change ContDiff ℝ k (fun z : Fin 0 → ℂ => diskWord word z)
    simpa only [diskWord_nil] using
      (contDiff_const : ContDiff ℝ k (fun _ : Fin 0 → ℂ => (1 : Matrix (Fin n) (Fin n) ℂ)))
  | succ m ih =>
    change ContDiff ℝ k (fun z : Fin (m + 1) → ℂ => diskWord word z)
    have htail : ContDiff ℝ k (fun z : Fin (m + 1) → ℂ => fun i : Fin m => z i.succ) :=
      contDiff_pi.mpr fun i => contDiff_apply ℝ ℂ i.succ
    simpa only [diskWord_succ, Function.comp_apply] using contDiff_matrix_mul
      ((contDiff_diskRotation k (word 0)).comp (contDiff_apply ℝ ℂ 0))
      ((ih (fun i => word i.succ)).comp htail)

end CompactIncidence
