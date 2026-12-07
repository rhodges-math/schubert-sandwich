import SchubertSandwich.Paper.ConditionalBox.NumeratorScalars
import SchubertSandwich.Paper.ConditionalBox.MatrixNumerator
import SchubertSandwich.CompactIncidence.PolarDerivatives
import SchubertSandwich.CompactIncidence.Embedding

/-! # Clear the radius and angle factors on an embedded polar rotation -/

noncomputable section

namespace Sandwich

open CompactIncidence RationalRotations MvPolynomial

private abbrev BoxP (d : ℕ) := MvPolynomial (Fin d) ℂ

private def boxRotationBlock {d : ℕ} (negative : Bool) (r a : Fin d) :
    Matrix (Fin 2) (Fin 2) (BoxP d) :=
  let diagonal := boxRadialNumerator r * boxCoordinateQuadratic a
  let radial := boxRadialSineNumerator r
  !![diagonal, -(radial * boxPhaseNumerator negative true a);
    radial * boxPhaseNumerator negative false a, diagonal]

private theorem boxRotationDiagonal_degree {d : ℕ} (r a : Fin d) :
    (boxRadialNumerator r * boxCoordinateQuadratic a).totalDegree ≤ 4 :=
  (totalDegree_mul _ _).trans
    (Nat.add_le_add (boxRadialNumerator_degree r) (boxCoordinateQuadratic_degree a))

private theorem boxRotationOffDiagonal_degree {d : ℕ} (negative conjugate : Bool) (r a : Fin d) :
    (boxRadialSineNumerator r * boxPhaseNumerator negative conjugate a).totalDegree ≤ 4 :=
  (totalDegree_mul _ _).trans ((Nat.add_le_add (boxRadialSineNumerator_degree r)
    (boxPhaseNumerator_degree negative conjugate a)).trans (by decide))

private theorem boxRotationBlock_degree {d : ℕ} (negative : Bool) (r a : Fin d) (i j : Fin 2) :
    (boxRotationBlock negative r a i j).totalDegree ≤ 4 := by
  fin_cases i <;> fin_cases j
  · exact boxRotationDiagonal_degree r a
  · simpa [boxRotationBlock] using boxRotationOffDiagonal_degree negative true r a
  · exact boxRotationOffDiagonal_degree negative false r a
  · exact boxRotationDiagonal_degree r a

private theorem boxRotationBlock_eval {d : ℕ} (negative : Bool) (r a : Fin d) (x : Fin d → ℝ) :
    (boxRotationBlock negative r a).map (eval (Complex.ofReal ∘ x)) =
      ((1 + x r ^ 2) * (1 + x a ^ 2) : ℝ) •
        polarRotation (x r) (rationalSemicircleAngle negative (x a)) := by
  have hr : (1 + (x r : ℂ)^2) ≠ 0 := by exact_mod_cast (ne_of_gt (radial_denominator_pos (x r)))
  rw [polarRotation_eq_phaseMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boxRotationBlock, phaseMatrix, radialA, radialU, Matrix.map_apply, Matrix.smul_apply,
      Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_pow, Complex.ofReal_sub, boxRadialNumerator, boxRadialSineNumerator,
      boxCoordinateQuadratic_eval, boxPhaseNumerator_eval] <;>
    field_simp [hr]

/-- Insert a scaled block and put the same denominator on the untouched identity block. -/
def BoxMatrixNumerator.embedBlock {d m n : ℕ}
    {s : Finset (Fin d)} {M : (Fin d → ℝ) → Matrix (Fin m) (Fin m) ℂ}
    (A : BoxMatrixNumerator s M) (e : Fin m ↪ Fin n) :
    BoxMatrixNumerator s (fun x => CompactIncidence.blockEmbed e (M x)) := by
  classical
  let E := blockIndexEquiv e
  let D : Matrix {i : Fin n // i ∉ Set.range e} {i : Fin n // i ∉ Set.range e} (BoxP d) :=
    fun i j => if i = j then slabDenominatorFactors s else 0
  let B := Matrix.reindex E E (Matrix.fromBlocks A.entries 0 0 D)
  refine ⟨B, ?_, ?_⟩
  · intro i j
    change ((Matrix.fromBlocks A.entries 0 0 D) (E.symm i) (E.symm j)).totalDegree ≤ _
    cases E.symm i <;> cases E.symm j <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    · exact A.degree_le _ _
    · simp
    · simp
    · unfold D
      split
      · exact slabDenominatorFactors_degree s
      · simp
  · intro x
    ext i j
    change eval (Complex.ofReal ∘ x) ((Matrix.fromBlocks A.entries 0 0 D) (E.symm i) (E.symm j)) =
      (slabDenominatorValue s x : ℂ) * (Matrix.fromBlocks (M x) 0 0 1) (E.symm i) (E.symm j)
    cases E.symm i <;> cases E.symm j <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    · simpa only [Matrix.map_apply, Matrix.smul_apply, Complex.real_smul] using
        congrFun (congrFun (A.eval_entries x) _) _
    · simp
    · simp
    · simp [D, Matrix.one_apply]
      split_ifs <;> simp [slabDenominatorFactors_eval]

/-- A disk rotation uses exactly its two distinct radius and angle coordinates. -/
def targetBoxDiskRotationNumerator {d n : ℕ} (negative : Bool) (label : Fin (n - 1))
    (r a : Fin d) (distinct : r ≠ a) :
    BoxMatrixNumerator ({r, a} : Finset (Fin d)) (fun x =>
      diskRotation label ((x r : ℂ) * unitPhase (rationalSemicircleAngle negative (x a)))) := by
  let R : BoxMatrixNumerator ({r, a} : Finset (Fin d)) (fun x =>
      polarRotation (x r) (rationalSemicircleAngle negative (x a))) := {
    entries := boxRotationBlock negative r a
    degree_le := fun i j => by
      rw [Finset.card_pair distinct]
      exact boxRotationBlock_degree negative r a i j
    eval_entries := fun x => by
      have hden : slabDenominatorValue ({r, a} : Finset (Fin d)) x =
          (1 + x r ^ 2) * (1 + x a ^ 2) := by
        unfold slabDenominatorValue
        simp [distinct]
      rw [hden]
      exact boxRotationBlock_eval negative r a x
  }
  exact R.embedBlock (adjacentEmbedding label)

end Sandwich
