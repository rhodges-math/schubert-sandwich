import SchubertSandwich.FlagVarieties.Charts.BigCellBaseChange

/-!
# Trivialization of the orbit map over a big cell

The inverse image of a big cell under the orbit map is an affine determinant-open subscheme. Its
coordinate ring is isomorphic to the tensor product of the big-cell coordinate ring and the
Borel coordinate ring.
-/

noncomputable section

namespace FlagVarieties

open AlgebraicGeometry CategoryTheory
open Foundations Foundations.QuotientCharts
open scoped TensorProduct

universe u

variable (R : Type u) [CommRing R] {n : ℕ}

variable {R}

variable (v : Equiv.Perm (Fin n))

/-! ### The coordinate rings of `D(f_v)` and of `bigCell v × B` -/

variable (R) in
/-- `𝒪(GLₙ)[1/f_v]`, the coordinate ring of `D(f_v) = π⁻¹(bigCell v)`. -/
def BigCellPreimageRing : Type u :=
  Localization.Away (bigCellFunction R v)

/-- The determinant-open preimage coordinate ring inherits its commutative ring structure from
localization. -/
instance : CommRing (BigCellPreimageRing R v) :=
  inferInstanceAs (CommRing (Localization.Away (bigCellFunction R v)))

/-- Localization makes the determinant-open preimage ring an algebra over the general-linear
coordinate ring. -/
instance : Algebra (GLCoord R n) (BigCellPreimageRing R v) :=
  inferInstanceAs (Algebra (GLCoord R n) (Localization.Away (bigCellFunction R v)))

/-- The determinant-open general-linear coordinate ring remains an algebra over the coefficient
ring. -/
instance : Algebra R (BigCellPreimageRing R v) :=
  inferInstanceAs (Algebra R (Localization.Away (bigCellFunction R v)))

/-- Coefficient scalars act on the determinant-open preimage through the general-linear
coordinate ring. -/
instance : IsScalarTower R (GLCoord R n) (BigCellPreimageRing R v) :=
  inferInstanceAs (IsScalarTower R (GLCoord R n) (Localization.Away (bigCellFunction R v)))

/-- The preimage coordinate ring is the localization at the product of selected block
determinants. -/
instance : IsLocalization.Away (bigCellFunction R v) (BigCellPreimageRing R v) :=
  inferInstanceAs
    (IsLocalization.Away (bigCellFunction R v) (Localization.Away (bigCellFunction R v)))

variable (R) in
/-- The restriction `𝒪(GLₙ) → 𝒪(GLₙ)[1/f_v]`. -/
def preimageInclusion : GLCoord R n →ₐ[R] BigCellPreimageRing R v :=
  IsScalarTower.toAlgHom R (GLCoord R n) (BigCellPreimageRing R v)

/-- The inclusion of general-linear coordinates into the determinant-open preimage is its
localization algebra map. -/
theorem preimageInclusion_apply (f : GLCoord R n) :
    preimageInclusion R v f = algebraMap (GLCoord R n) (BigCellPreimageRing R v) f :=
  rfl

variable (R) in
/-- `C_v ⊗_R 𝒪(B)`, the coordinate ring of `bigCell v × B`. -/
def BigCellProductRing : Type u :=
  bigCellRing R v ⊗[R] BorelCoord R n

/-- The big-cell/Borel product coordinate ring is a commutative tensor-product algebra. -/
instance : CommRing (BigCellProductRing R v) :=
  inferInstanceAs (CommRing (bigCellRing R v ⊗[R] BorelCoord R n))

/-- The coefficient ring acts on the tensor product of the big-cell and Borel coordinate
algebras. -/
instance : Algebra R (BigCellProductRing R v) :=
  inferInstanceAs (Algebra R (bigCellRing R v ⊗[R] BorelCoord R n))

variable (R) in
/-- The first factor `C_v → C_v ⊗ 𝒪(B)`. -/
def prodInl : bigCellRing R v →ₐ[R] BigCellProductRing R v :=
  Algebra.TensorProduct.includeLeft

variable (R) in
/-- The second factor `𝒪(B) → C_v ⊗ 𝒪(B)`. -/
def prodInr : BorelCoord R n →ₐ[R] BigCellProductRing R v :=
  Algebra.TensorProduct.includeRight

/-- The map out of `C_v ⊗ 𝒪(B)` given on the two factors. -/
def prodLift {A : Type u} [CommRing A] [Algebra R A] (α : bigCellRing R v →ₐ[R] A)
    (β : BorelCoord R n →ₐ[R] A) : BigCellProductRing R v →ₐ[R] A :=
  Algebra.TensorProduct.lift α β fun _ _ => Commute.all _ _

/-- The tensor-product evaluation restricts to the prescribed evaluation on big-cell
coordinates. -/
theorem prodLift_comp_prodInl {A : Type u} [CommRing A] [Algebra R A]
    (α : bigCellRing R v →ₐ[R] A) (β : BorelCoord R n →ₐ[R] A) :
    (prodLift v α β).comp (prodInl R v) = α :=
  Algebra.TensorProduct.lift_comp_includeLeft _ _ fun _ _ => Commute.all _ _

/-- The tensor-product evaluation restricts to the prescribed evaluation on Borel coordinates. -/
theorem prodLift_comp_prodInr {A : Type u} [CommRing A] [Algebra R A]
    (α : bigCellRing R v →ₐ[R] A) (β : BorelCoord R n →ₐ[R] A) :
    (prodLift v α β).comp (prodInr R v) = β :=
  Algebra.TensorProduct.lift_comp_includeRight _ _ fun _ _ => Commute.all _ _

/-- An algebra map from the big-cell/Borel product ring is determined by its restrictions to
both coordinate rings. -/
theorem prod_algHom_ext {A : Type u} [CommRing A] [Algebra R A]
    {f g : BigCellProductRing R v →ₐ[R] A}
    (h₁ : f.comp (prodInl R v) = g.comp (prodInl R v))
    (h₂ : f.comp (prodInr R v) = g.comp (prodInr R v)) : f = g :=
  Algebra.TensorProduct.ext h₁ h₂

/-! ### The trivialization -/

/-- Every evaluation of the universal Borel matrix is upper triangular. -/
theorem borelMatrix_map_blockTriangular {A : Type u} [CommRing A] [Algebra R A]
    (f : BorelCoord R n →ₐ[R] A) : ((borelMatrix R n).map f).BlockTriangular id :=
  blockTriangular_map_algHom (borelMatrix_blockTriangular R n) f

/-- `ẇ u ⊗ 1` written as `ẇ (u ⊗ 1)`. -/
theorem exists_universalMatrix_map {A : Type u} [CommRing A] [Algebra R A]
    (a : bigCellRing R v →ₐ[R] A) :
    ∃ u : Matrix (Fin n) (Fin n) A, IsLowerUnitriangular u ∧
      (bigCellUniversalMatrix R v).map a =
        (v.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) A) * u := by
  obtain ⟨u, hu, he⟩ := bigCellMatrix_eq_perm_mul (inBigCell_bigCellUniversalFlag R v)
  refine ⟨u.map a, isLowerUnitriangular_map_algHom hu a, ?_⟩
  rw [bigCellUniversalMatrix, he, map_mul_algHom, permMatrix_map]

variable (R) in
/-- The matrix `s_v(x) · b` over `C_v ⊗ 𝒪(B)`. -/
def trivMatrix : Matrix (Fin n) (Fin n) (BigCellProductRing R v) :=
  (bigCellUniversalMatrix R v).map (prodInl R v) * (borelMatrix R n).map (prodInr R v)

/-- The product of the universal big-cell frame and universal Borel frame has invertible
determinant. -/
theorem isUnit_det_trivMatrix : IsUnit (trivMatrix R v).det := by
  rw [trivMatrix, Matrix.det_mul]
  exact (isUnit_det_map_algHom _ (isUnit_det_bigCellMatrix _)).mul
    (isUnit_det_map_algHom _ (isUnit_det_borelMatrix R n))

variable (R) in
/-- The comorphism of `bigCell v × B → GLₙ`, `(x, b) ↦ s_v(x) · b`. -/
def trivComorphism : GLCoord R n →ₐ[R] BigCellProductRing R v :=
  glPointOfMatrix R (trivMatrix R v) (isUnit_det_trivMatrix v)

/-- Evaluating the universal general-linear matrix at the product comorphism gives the big-
cell/Borel product matrix. -/
theorem pointMatrix_trivComorphism :
    GLScheme.pointMatrix R n (trivComorphism R v) = trivMatrix R v :=
  pointMatrix_glPointOfMatrix R _ _

/-- The product of selected block determinants becomes invertible under the big-cell/Borel
product evaluation. -/
theorem isUnit_trivComorphism_bigCellFunction :
    IsUnit (trivComorphism R v (bigCellFunction R v)) := by
  refine (isUnit_map_bigCellFunction_iff v (trivComorphism R v)).mpr ?_
  obtain ⟨u, hu, hW⟩ := exists_universalMatrix_map v (prodInl R v)
  exact inBigCell_matrixFlag_of_eq v hu (isUnit_det_map_algHom _ (isUnit_det_borelMatrix R n))
    (borelMatrix_map_blockTriangular _) (by rw [pointMatrix_trivComorphism, trivMatrix, hW]) _

variable (R) in
/-- The comorphism `𝒪(GLₙ)[1/f_v] → C_v ⊗ 𝒪(B)` of `bigCell v × B → D(f_v)`,
`(x, b) ↦ s_v(x) · b`. -/
def trivForward : BigCellPreimageRing R v →ₐ[R] BigCellProductRing R v :=
  IsLocalization.Away.liftAlgHom (S := BigCellPreimageRing R v) (bigCellFunction R v)
    (isUnit_trivComorphism_bigCellFunction v)

/-- The forward trivialization evaluates general-linear coordinates by the universal big-
cell/Borel product. -/
theorem trivForward_algebraMap (f : GLCoord R n) :
    trivForward R v (algebraMap (GLCoord R n) (BigCellPreimageRing R v) f) =
      trivComorphism R v f :=
  IsLocalization.Away.lift_eq _ (isUnit_trivComorphism_bigCellFunction v) f

/-- The forward trivialization composed with localization of general-linear coordinates is the
product comorphism. -/
theorem trivForward_comp_preimageInclusion :
    (trivForward R v).comp (preimageInclusion R v) = trivComorphism R v :=
  AlgHom.ext fun f => trivForward_algebraMap v f

variable (R) in
/-- The generic matrix over `𝒪(GLₙ)[1/f_v]`. -/
def preimageMatrix : Matrix (Fin n) (Fin n) (BigCellPreimageRing R v) :=
  GLScheme.pointMatrix R n (preimageInclusion R v)

/-- The universal matrix on the determinant-open general-linear preimage has invertible
determinant. -/
theorem isUnit_det_preimageMatrix : IsUnit (preimageMatrix R v).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (generalLinearMatrixAt_isUnit R _ n _)

/-- The universal frame on the determinant-open preimage represents a flag in the selected big
cell. -/
theorem inBigCell_preimageMatrix :
    InBigCell v (matrixFlag (preimageMatrix R v) (isUnit_det_preimageMatrix v)) :=
  (isUnit_map_bigCellFunction_iff v (preimageInclusion R v)).mp
    (IsLocalization.Away.algebraMap_isUnit (bigCellFunction R v))

variable (R) in
/-- The `B`-component `s_v(π g)⁻¹ g` of the generic point of `D(f_v)`. -/
def preimageBorelMatrix : Matrix (Fin n) (Fin n) (BigCellPreimageRing R v) :=
  (bigCellMatrix (inBigCell_preimageMatrix (R := R) v))⁻¹ * preimageMatrix R v

/-- The residual factor of the normalized big-cell frame is upper triangular. -/
theorem preimageBorelMatrix_upper : (preimageBorelMatrix R v).BlockTriangular id :=
  (matrixFlag_eq_iff _ _ (isUnit_det_bigCellMatrix _) (isUnit_det_preimageMatrix v)).mp
    (matrixFlag_bigCellMatrix _)

/-- The residual upper triangular factor has invertible determinant. -/
theorem isUnit_det_preimageBorelMatrix : IsUnit (preimageBorelMatrix R v).det := by
  rw [preimageBorelMatrix, Matrix.det_mul, Matrix.det_nonsing_inv]
  exact (isUnit_ringInverse.mpr (isUnit_det_bigCellMatrix _)).mul (isUnit_det_preimageMatrix v)

/-- The normalized big-cell frame times its residual Borel factor equals the original universal
frame. -/
theorem mul_preimageBorelMatrix :
    bigCellMatrix (inBigCell_preimageMatrix (R := R) v) * preimageBorelMatrix R v =
      preimageMatrix R v := by
  rw [preimageBorelMatrix, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_det_bigCellMatrix _), Matrix.one_mul]

variable (R) in
/-- The point of `B` given by `s_v(π g)⁻¹ g`. -/
def trivBorelPart : BorelCoord R n →ₐ[R] BigCellPreimageRing R v :=
  borelPointOfMatrix R (preimageBorelMatrix R v) (isUnit_det_preimageBorelMatrix (R := R) v)
    (preimageBorelMatrix_upper (R := R) v)

/-- The Borel component of inverse trivialization evaluates the universal Borel matrix to the
residual frame. -/
theorem borelMatrix_map_trivBorelPart :
    (borelMatrix R n).map (trivBorelPart R v) = preimageBorelMatrix R v :=
  borelMatrix_map_borelPointOfMatrix R _ _ _

variable (R) in
/-- The comorphism `C_v ⊗ 𝒪(B) → 𝒪(GLₙ)[1/f_v]` of `g ↦ (π(g), s_v(π g)⁻¹ g)`. -/
def trivBackward : BigCellProductRing R v →ₐ[R] BigCellPreimageRing R v :=
  prodLift v (bigCellPoint R (inBigCell_preimageMatrix v)) (trivBorelPart R v)

/-- Applying inverse trivialization to the product comorphism recovers localization of the
general-linear coordinates. -/
theorem trivBackward_comp_trivComorphism :
    (trivBackward R v).comp (trivComorphism R v) = preimageInclusion R v := by
  apply glCoord_algHom_ext R
  rw [pointMatrix_comp, pointMatrix_trivComorphism, trivMatrix, map_mul_algHom,
    map_map_algHom, map_map_algHom, trivBackward, prodLift_comp_prodInl, prodLift_comp_prodInr,
    map_bigCellPoint, borelMatrix_map_trivBorelPart, mul_preimageBorelMatrix]
  rfl

/-- Forward and inverse trivialization compose to the identity on the determinant-open preimage
coordinate ring. -/
theorem trivBackward_comp_trivForward :
    (trivBackward R v).comp (trivForward R v) = AlgHom.id R _ := by
  apply AlgHom.toRingHom_injective
  refine IsLocalization.ringHom_ext (Submonoid.powers (bigCellFunction R v))
    (RingHom.ext fun f => ?_)
  change trivBackward R v (trivForward R v (algebraMap _ _ f)) = algebraMap _ _ f
  rw [trivForward_algebraMap, ← preimageInclusion_apply, ← trivBackward_comp_trivComorphism]
  rfl

/-- The relation `s_v(π g) · (s_v(π g)⁻¹ g) = g`, read in `C_v ⊗ 𝒪(B)`. -/
theorem trivForward_map_relation :
    (bigCellMatrix (inBigCell_preimageMatrix (R := R) v)).map (trivForward R v) *
        (preimageBorelMatrix R v).map (trivForward R v) = trivMatrix R v := by
  rw [← map_mul_algHom, mul_preimageBorelMatrix, preimageMatrix, ← pointMatrix_comp,
    trivForward_comp_preimageInclusion, pointMatrix_trivComorphism]

/-- Forward trivialization sends the extracted normalized frame to the universal frame of the
big-cell factor. -/
theorem trivForward_bigCellMatrix :
    (bigCellMatrix (inBigCell_preimageMatrix (R := R) v)).map (trivForward R v) =
      (bigCellUniversalMatrix R v).map (prodInl R v) := by
  obtain ⟨uQ, huQ, hQ⟩ := bigCellMatrix_eq_perm_mul (inBigCell_preimageMatrix (R := R) v)
  obtain ⟨u, hu, hW⟩ := exists_universalMatrix_map v (prodInl R v)
  have hM : (bigCellMatrix (inBigCell_preimageMatrix (R := R) v)).map (trivForward R v) =
      (v.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) _) * uQ.map (trivForward R v) := by
    rw [hQ, map_mul_algHom, permMatrix_map]
  have hrel := trivForward_map_relation (R := R) v
  rw [trivMatrix, hM, hW] at hrel
  have he := eq_of_perm_mul_mul_eq v (isLowerUnitriangular_map_algHom huQ (trivForward R v)) hu
    (isUnit_det_map_algHom _ (isUnit_det_preimageBorelMatrix v))
    (isUnit_det_map_algHom _ (isUnit_det_borelMatrix R n))
    (blockTriangular_map_algHom (preimageBorelMatrix_upper v) _)
    (borelMatrix_map_blockTriangular _) hrel
  rw [hM, hW, he]

/-- Forward trivialization sends the residual frame to the universal matrix of the Borel
factor. -/
theorem trivForward_preimageBorelMatrix :
    (preimageBorelMatrix R v).map (trivForward R v) = (borelMatrix R n).map (prodInr R v) := by
  have hrel := trivForward_map_relation (R := R) v
  rw [trivForward_bigCellMatrix, trivMatrix] at hrel
  have hu : IsUnit ((bigCellUniversalMatrix R v).map (prodInl R v)).det :=
    isUnit_det_map_algHom _ (isUnit_det_bigCellMatrix _)
  exact ((Matrix.isUnit_iff_isUnit_det _).mpr hu).mul_left_cancel hrel

/-- Inverse and forward trivialization compose to the identity on the big-cell/Borel product
coordinate ring. -/
theorem trivForward_comp_trivBackward :
    (trivForward R v).comp (trivBackward R v) = AlgHom.id R _ := by
  apply prod_algHom_ext v
  · apply bigCellRing_algHom_ext v
    rw [AlgHom.id_comp, AlgHom.comp_assoc, trivBackward, prodLift_comp_prodInl,
      ← map_map_algHom, map_bigCellPoint, trivForward_bigCellMatrix]
  · apply borelMatrix_algHom_ext
    rw [AlgHom.id_comp, AlgHom.comp_assoc, trivBackward, prodLift_comp_prodInr,
      ← map_map_algHom, borelMatrix_map_trivBorelPart, trivForward_preimageBorelMatrix]

variable (R) in
/-- **Trivialization of the orbit map over a big cell**: the comorphism of
`bigCell v × B ≅ D(f_v) = π⁻¹(bigCell v)`, `(x, b) ↦ s_v(x) · b`, is an isomorphism
`𝒪(GLₙ)[1/f_v] ≃ₐ[R] C_v ⊗_R 𝒪(B)`. -/
def bigCellTrivialization : BigCellPreimageRing R v ≃ₐ[R] BigCellProductRing R v :=
  AlgEquiv.ofAlgHom (trivForward R v) (trivBackward R v) (trivForward_comp_trivBackward v)
    (trivBackward_comp_trivForward v)

/-- The big-cell product algebra equivalence restricts to the original general-linear product
comorphism. -/
theorem bigCellTrivialization_algebraMap (f : GLCoord R n) :
    bigCellTrivialization R v (algebraMap _ _ f) = trivComorphism R v f :=
  trivForward_algebraMap v f

end FlagVarieties
