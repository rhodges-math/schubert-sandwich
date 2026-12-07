import SchubertSandwich.PolynomialSystems.Elimination.AffineResultant
import SchubertSandwich.PolynomialSystems.Elimination.DiagonalSystems
import SchubertSandwich.PolynomialSystems.Elimination.ProjectiveCertificate

/-! # A nonsingular base point for the affine resultant pencil -/

namespace PolynomialSystems

open MvPolynomial

variable {K σ : Type*} [CommRing K]

/-- The linear-form coefficients of the homogenizing coordinate. -/
def chartLinearCoefficients : Option σ → K
  | none => 1
  | some _ => 0

variable {n : ℕ}

/-- A nonzero diagonal shift can be chosen with nonzero resultant at the chart
linear form. -/
theorem exists_shiftedDiagonal_resultant_ne_zero (d : ℕ) :
    ∃ a : ℂ, a ≠ 0 ∧ affineResultant (n := n) (shiftedDiagonalSystem d a) d
      chartLinearCoefficients ≠ 0 := by
  let F : Fin n → MvPolynomial (Fin n) (Polynomial ℂ) :=
    fun i => X i ^ d - C Polynomial.X
  let q := affineResultant F d chartLinearCoefficients
  have hs (a : ℂ) : q.eval a =
      affineResultant (n := n) (shiftedDiagonalSystem d a) d chartLinearCoefficients := by
    change (Polynomial.evalRingHom a) (affineResultant F d chartLinearCoefficients) = _
    rw [map_affineResultant]
    congr 1
    · funext i
      simp [F, shiftedDiagonalSystem]
    · funext i
      cases i <;> simp [chartLinearCoefficients]
  have hzero : q.eval 0 = 1 := by
    rw [hs]
    rw [show (shiftedDiagonalSystem d (0 : ℂ) : Fin n → _) = fun i => X i ^ d by
      funext i; simp [shiftedDiagonalSystem]]
    have hu : (chartLinearCoefficients : Option (Fin n) → ℂ) =
        fun i => if i = none then 1 else 0 := by
      funext i
      cases i <;> simp [chartLinearCoefficients]
    rw [hu]
    exact affineResultant_diagonal d
  have hq : q ≠ 0 := by intro he; simp [he] at hzero
  let bad := insert 0 {a : ℂ | q.IsRoot a}
  have hbad : bad.Finite := (Polynomial.finite_setOfPred_isRoot hq).insert 0
  obtain ⟨a, ha⟩ := (Set.infinite_univ.sdiff hbad).nonempty
  change a ∈ Set.univ \ bad at ha
  refine ⟨a, ?_, ?_⟩
  · intro h
    exact ha.2 (Set.mem_insert_iff.mpr (Or.inl h))
  · rw [← hs]
    intro h
    exact ha.2 (Set.mem_insert_iff.mpr (Or.inr h))

end PolynomialSystems
