import SchubertSandwich.CompactIncidence.BranchDistance
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-! # Common eigenvectors of the Hermitian parts of a unitary matrix

Their commuting real and imaginary parts admit a joint orthonormal eigenbasis.
Conjugating to this basis gives the individual contributions to the squared
distance from the identity.
-/

noncomputable section

namespace CompactIncidence

open Matrix Unitary Module.End
open scoped Classical Matrix.Norms.Frobenius ComplexOrder

variable {n : ℕ}

private theorem diagonalize_of_joint_basis (A : Matrix (Fin n) (Fin n) ℂ)
    (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (a : Fin n → ℂ)
    (heigen : ∀ i, A.toEuclideanLin (b i) = a i • b i) :
    let U : unitaryGroup (Fin n) ℂ :=
      ⟨(EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix b.toBasis,
        (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
    conjStarAlgAut ℂ _ (star U) A = diagonal a := by
  dsimp only
  let U : unitaryGroup (Fin n) ℂ :=
    ⟨(EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix b.toBasis,
      (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  have hcol (i : Fin n) : (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single i 1 = ⇑(b i) := by
    rw [mulVec_single_one]
    rfl
  have hstar (i : Fin n) :
      (star (U : Matrix (Fin n) (Fin n) ℂ)) *ᵥ ⇑(b i) = Pi.single i 1 := by
    rw [← hcol, mulVec_mulVec, coe_star_mul_self, one_mulVec]
  have hmul (i : Fin n) : A *ᵥ ⇑(b i) = a i • ⇑(b i) := by
    simpa only [toLpLin_apply, WithLp.ofLp_smul] using congrArg (WithLp.ofLp (p := 2)) (heigen i)
  change conjStarAlgAut ℂ _ (star U) A = diagonal a
  apply toEuclideanLin.injective <| (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.ext fun i => ?_
  simp only [conjStarAlgAut_star_apply, toLpLin_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, PiLp.ofLp_single, ← mulVec_mulVec, hcol, hmul,
    Matrix.diagonal_mulVec_single, mulVec_smul, hstar, WithLp.toLp_smul, PiLp.toLp_single, mul_one]
  apply PiLp.ext fun j => ?_
  simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

private theorem jointEigen_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {A B : E →ₗ[ℂ] E} (hs : A.IsSymmetric) (hy : B.IsSymmetric) :
    let V := fun j : Eigenvalues B × Eigenvalues A => eigenspace A j.2 ⊓ eigenspace B j.1
    OrthogonalFamily ℂ (fun j => ↥(V j)) (fun j => (V j).subtypeₗᵢ) := by
  let V := fun j : Eigenvalues B × Eigenvalues A => eigenspace A j.2 ⊓ eigenspace B j.1
  change OrthogonalFamily ℂ (fun j => ↥(V j)) (fun j => (V j).subtypeₗᵢ)
  intro j k h v w
  have hne : (j.1.val, j.2.val) ≠ (k.1.val, k.2.val) := by
    intro h'
    exact h (Prod.ext (Subtype.ext (congrArg Prod.fst h')) (Subtype.ext (congrArg Prod.snd h')))
  exact (hs.orthogonalFamily_eigenspace_inf_eigenspace hy) hne v w

private theorem jointEigen_isInternal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {A B : E →ₗ[ℂ] E} (hs : A.IsSymmetric) (hy : B.IsSymmetric) (hl : Commute A B) :
    DirectSum.IsInternal (fun j : Eigenvalues B × Eigenvalues A =>
      eigenspace A j.2 ⊓ eigenspace B j.1) := by
  let V := fun j : Eigenvalues B × Eigenvalues A => eigenspace A j.2 ⊓ eigenspace B j.1
  have hO : OrthogonalFamily ℂ (fun j => ↥(V j)) (fun j => (V j).subtypeₗᵢ) :=
    jointEigen_orthogonal hs hy
  change DirectSum.IsInternal V
  apply hO.isInternal_iff.mpr
  rw [Submodule.orthogonal_eq_bot_iff]
  apply eq_top_iff.mpr
  rw [← hs.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute hy hl]
  refine iSup_le fun a => iSup_le fun b => ?_
  by_cases ha : HasEigenvalue A a
  · by_cases hb : HasEigenvalue B b
    · exact le_iSup V (⟨b, hb⟩, ⟨a, ha⟩)
    · rw [not_ne_iff.mp (hasEigenvalue_iff.not.mp hb), inf_bot_eq]
      exact bot_le
  · rw [not_ne_iff.mp (hasEigenvalue_iff.not.mp ha), bot_inf_eq]
    exact bot_le

private theorem jointEigen_basis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {A B : E →ₗ[ℂ] E} (hs : A.IsSymmetric) (hy : B.IsSymmetric)
    (hl : Commute A B) (hdim : Module.finrank ℂ E = n) :
    ∃ (b : OrthonormalBasis (Fin n) ℂ E) (s lam : Fin n → ℝ),
      (∀ i, A (b i) = (s i : ℂ) • b i) ∧
        (∀ i, B (b i) = (lam i : ℂ) • b i) := by
  let V := fun j : Eigenvalues B × Eigenvalues A => eigenspace A j.2 ⊓ eigenspace B j.1
  have hO : OrthogonalFamily ℂ (fun j => ↥(V j)) (fun j => (V j).subtypeₗᵢ) :=
    jointEigen_orthogonal hs hy
  let hI := jointEigen_isInternal hs hy hl
  let b := hI.subordinateOrthonormalBasis hdim hO
  let e := fun i => hI.subordinateOrthonormalBasisIndex hdim i hO
  have he (i : Fin n) : b i ∈ V (e i) := hI.subordinateOrthonormalBasis_subordinate hdim i hO
  have hreal_s (i : Fin n) : (((e i).2.val).re : ℂ) = (e i).2.val := by
    exact RCLike.conj_eq_iff_re.mp (hs.conj_eigenvalue_eq_self (e i).2.property)
  have hreal_y (i : Fin n) : (((e i).1.val).re : ℂ) = (e i).1.val := by
    exact RCLike.conj_eq_iff_re.mp (hy.conj_eigenvalue_eq_self (e i).1.property)
  refine ⟨b, fun i => (e i).2.val.re, fun i => (e i).1.val.re, ?_, ?_⟩
  · intro i
    rw [hreal_s]
    exact mem_eigenspace_iff.mp (Submodule.mem_inf.mp (he i)).1
  · intro i
    rw [hreal_y]
    exact mem_eigenspace_iff.mp (Submodule.mem_inf.mp (he i)).2

/-- Two commuting Hermitian matrices are diagonal in a common orthonormal basis
with real eigenvalues. -/
theorem commutingHermitian_common_basis {S Y : Matrix (Fin n) (Fin n) ℂ}
    (hS : S.IsHermitian) (hY : Y.IsHermitian) (hc : Commute S Y) :
    ∃ (U : unitaryGroup (Fin n) ℂ) (s lam : Fin n → ℝ),
      conjStarAlgAut ℂ _ U S = diagonal (fun i => (s i : ℂ)) ∧
        conjStarAlgAut ℂ _ U Y = diagonal (fun i => (lam i : ℂ)) := by
  have hs := isSymmetric_toEuclideanLin_iff.mpr hS
  have hy := isSymmetric_toEuclideanLin_iff.mpr hY
  let A := S.toEuclideanLin
  let B := Y.toEuclideanLin
  have hl : Commute A B := by
    change A.comp B = B.comp A
    exact (toLpLin_mul_same 2 S Y).symm.trans
      ((congrArg (toLpLin 2 2) hc.eq).trans (toLpLin_mul_same 2 Y S))
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := by
    simp [finrank_euclideanSpace]
  obtain ⟨b, s, lam, ha, hb⟩ := jointEigen_basis hs hy hl hdim
  refine ⟨star ⟨(EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix b.toBasis,
    (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩, s, lam,
    diagonalize_of_joint_basis S b _ ha, diagonalize_of_joint_basis Y b _ hb⟩

/-- One common eigenvector contributes the sum of the two real coordinate squares. -/
theorem eigenvectorContribution_spec (s lam : ℝ) (hs : s ^ 2 + lam ^ 2 = 1) :
    ‖(s : ℂ) + Complex.I * (lam : ℂ) - 1‖ ^ 2 = (s - 1) ^ 2 + lam ^ 2 ∧
      (s - 1) ^ 2 + lam ^ 2 = 2 * (1 - s) := by
  constructor
  · rw [Complex.sq_norm]
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]
  · nlinarith

/-- The squared Frobenius norm of a diagonal matrix with real diagonal. -/
theorem hermitian_real_diagonal_norm_sq (lam : Fin n → ℝ) :
    ‖(diagonal fun i => (lam i : ℂ))‖ ^ 2 = ∑ i, lam i ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_normSq]
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.diagonal_apply, apply_ite, Complex.normSq_ofReal, sq]

/-- On a common orthonormal eigenbasis, the positive real-part condition is
pointwise positivity, and the distance is the sum of the individual contributions. -/
theorem unitaryBranchSpectrum_spec {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : G ∈ unitaryGroup (Fin n) ℂ) :
    ∃ s lam : Fin n → ℝ, (∀ i, s i ^ 2 + lam i ^ 2 = 1) ∧
      ((realHermitian G).PosDef ↔ ∀ i, 0 < s i) ∧
      ‖imaginaryHermitian G‖ ^ 2 = ∑ i, lam i ^ 2 ∧
      squaredIdentityDistance G = ∑ i, 2 * (1 - s i) := by
  obtain ⟨U, s, lam, hs, hlam⟩ := commutingHermitian_common_basis
    (realHermitian_isHermitian G) (imaginaryHermitian_isHermitian G)
    (unitary_real_imaginary_commute hG)
  let C := conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U
  change C (realHermitian G) = _ at hs
  change C (imaginaryHermitian G) = _ at hlam
  have habs (i : Fin n) : s i ^ 2 + lam i ^ 2 = 1 := by
    have hsum := congrArg C (unitary_real_imaginary_sq hG)
    rw [map_add, map_pow, map_pow, hs, hlam, diagonal_pow, diagonal_pow, map_one] at hsum
    have hi := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) hsum
    exact_mod_cast (by simpa only [Matrix.add_apply, diagonal_apply_eq, Matrix.one_apply_eq,
      Pi.pow_apply] using hi :
      (s i : ℂ) ^ 2 + (lam i : ℂ) ^ 2 = 1)
  refine ⟨s, lam, habs, ?_, ?_, ?_⟩
  · have hi : (C (realHermitian G)).PosDef ↔ (realHermitian G).PosDef :=
      (isUnit_coe (U := U)).posDef_star_right_conjugate_iff
    rw [← hi, hs, posDef_diagonal_iff]
    exact forall_congr' fun i => by
      exact ⟨fun hp => (RCLike.pos_iff.mp hp).1,
        fun hpos => RCLike.pos_iff.mpr ⟨hpos, by simp⟩⟩
  · rw [← norm_unitary_conjugate U.property (imaginaryHermitian G)]
    change ‖C (imaginaryHermitian G)‖ ^ 2 = _
    rw [hlam]
    exact hermitian_real_diagonal_norm_sq lam
  · have hC : C G = diagonal (fun i => (s i : ℂ) + Complex.I * (lam i : ℂ)) := by
      nth_rw 1 [← real_imaginary_decomposition G]
      rw [map_add, map_smul, hs, hlam, ← diagonal_smul, ← diagonal_add]
      rfl
    rw [← squaredIdentityDistance_conjugate U.property G]
    change squaredIdentityDistance (C G) = _
    rw [hC, squaredIdentityDistance_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.sq_norm]
    exact (eigenvectorContribution_spec (s i) (lam i) (habs i)).1.trans
      (eigenvectorContribution_spec (s i) (lam i) (habs i)).2

end CompactIncidence
