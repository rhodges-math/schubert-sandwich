import SchubertSandwich.CompactIncidence.HermitianCoordinates
import SchubertSandwich.CompactIncidence.HermitianIndex
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum

/-! # The pole-free target coordinates

The imaginary Hermitian part of a matrix is `(G-G*)/(2i)`. Two such parts are
recorded by real diagonal and real/imaginary strict-lower entries in `2n²` coordinates.
-/

noncomputable section

namespace CompactIncidence

variable {n : ℕ}

/-- The imaginary Hermitian part of a complex matrix. -/
def imaginaryHermitian (G : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (G i j - star (G j i)) / (2 * Complex.I)

/-- The real entries of the imaginary Hermitian part average transposed imaginary parts. -/
theorem imaginaryHermitian_re (G : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (imaginaryHermitian G i j).re = ((G i j).im + (G j i).im) / 2 := by
  norm_num [imaginaryHermitian, Complex.div_re, Complex.normSq_apply]
  ring

/-- The imaginary entries are half the transposed real-part difference. -/
theorem imaginaryHermitian_im (G : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (imaginaryHermitian G i j).im = ((G j i).re - (G i j).re) / 2 := by
  norm_num [imaginaryHermitian, Complex.div_im, Complex.normSq_apply]
  ring

/-- The imaginary part used by the target map is Hermitian for every matrix. -/
theorem imaginaryHermitian_isHermitian (G : Matrix (Fin n) (Fin n) ℂ) :
    (imaginaryHermitian G).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  apply Complex.ext <;>
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im,
      imaginaryHermitian_re, imaginaryHermitian_im] <;> ring

/-- The imaginary Hermitian part is the scalar multiple of the matrix minus its adjoint. -/
theorem imaginaryHermitian_eq_smul (G : Matrix (Fin n) (Fin n) ℂ) :
    imaginaryHermitian G = (2 * Complex.I)⁻¹ • (G - star G) := by
  ext i j
  simp only [imaginaryHermitian, Matrix.smul_apply, Matrix.sub_apply, Matrix.star_apply,
    smul_eq_mul, div_eq_mul_inv]
  ring

/-- Two successive blocks of diagonal-first Hermitian coordinates. -/
def targetIndexEquiv (n : ℕ) : Fin 2 × (Fin n × Fin n) ≃ Fin (2 * (n * n)) :=
  ((Equiv.refl (Fin 2)).prodCongr (hermitianIndexEquiv n)).trans finProdFinEquiv

/-- The target index selects a matrix block and then a diagonal-first Hermitian coordinate. -/
theorem targetIndexEquiv_val (b : Fin 2) (i j : Fin n) :
    (targetIndexEquiv n (b, (i, j))).val =
      b.val * (n * n) + hermitianCoordinateNumber n i.val j.val := by
  change (hermitianIndexEquiv n (i, j)).val + (n * n) * b.val = _
  rw [hermitianIndexEquiv_val]
  ac_rfl

/-- Natural division selects the target matrix block. -/
theorem targetIndexEquiv_symm_fst_val (a : Fin (2 * (n * n))) :
    ((targetIndexEquiv n).symm a).1.val = a.val / (n * n) := rfl

/-- The natural diagonal-first decoder selects the row of the array entry. -/
theorem targetIndexEquiv_symm_row_val (a : Fin (2 * (n * n))) :
    ((targetIndexEquiv n).symm a).2.1.val =
      (hermitianCoordinateDecode n (a.val % (n * n))).1 :=
  congrArg Prod.fst (hermitianIndexEquiv_symm_val (finProdFinEquiv.symm a).2)

/-- The natural diagonal-first decoder selects the column of the array entry. -/
theorem targetIndexEquiv_symm_col_val (a : Fin (2 * (n * n))) :
    ((targetIndexEquiv n).symm a).2.2.val =
      (hermitianCoordinateDecode n (a.val % (n * n))).2 :=
  congrArg Prod.snd (hermitianIndexEquiv_symm_val (finProdFinEquiv.symm a).2)

/-- Pole-free real target coordinates for a pair of matrices. -/
def targetCoords (G : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :
    Fin (2 * (n * n)) → ℝ := fun a =>
  let p := (targetIndexEquiv n).symm a
  hermitianCoords (imaginaryHermitian (if p.1 = 0 then G.1 else G.2)) p.2.1 p.2.2

/-- A coordinate of the first target matrix is recorded in the first square block. -/
theorem targetCoords_first
    (G : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    targetCoords G (targetIndexEquiv n (0, (i, j))) =
      hermitianCoords (imaginaryHermitian G.1) i j := by
  simp [targetCoords]

/-- A coordinate of the second target matrix is recorded in the second square block. -/
theorem targetCoords_second
    (G : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    targetCoords G (targetIndexEquiv n (1, (i, j))) =
      hermitianCoords (imaginaryHermitian G.2) i j := by
  simp [targetCoords]

/-- The target coordinate projection commutes with multiplication by a real scalar. -/
theorem targetCoords_real_smul (c : ℝ)
    (G : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :
    targetCoords (c • G.1, c • G.2) = c • targetCoords G := by
  funext a
  simp only [Pi.smul_apply, smul_eq_mul]
  unfold targetCoords
  dsimp only
  split_ifs <;> unfold hermitianCoords <;> split_ifs <;>
    simp only [imaginaryHermitian_re, imaginaryHermitian_im, Matrix.smul_apply,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;> ring

/-- The pole-free target coordinate map is additive on matrix pairs. -/
theorem targetCoords_add
    (G H : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :
    targetCoords (G + H) = targetCoords G + targetCoords H := by
  funext a
  simp only [Pi.add_apply]
  unfold targetCoords
  dsimp only
  split_ifs <;> unfold hermitianCoords <;> split_ifs <;>
    simp only [imaginaryHermitian_re, imaginaryHermitian_im, Prod.fst_add, Prod.snd_add,
      Matrix.add_apply,
      Complex.add_re, Complex.add_im] <;> ring

end CompactIncidence
