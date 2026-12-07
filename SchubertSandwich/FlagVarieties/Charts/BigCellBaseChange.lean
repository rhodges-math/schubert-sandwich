import SchubertSandwich.FlagVarieties.Charts.BigCellFunction

/-!
# Base change of big-cell matrices and coordinate rings

Matrix flags and big-cell coordinate maps commute with change of coefficients. Invertibility and
triangularity are preserved under the induced ring homomorphisms.
-/

noncomputable section

namespace FlagVarieties

open AlgebraicGeometry CategoryTheory
open Foundations Foundations.QuotientCharts
open scoped TensorProduct

universe u

variable (R : Type u) [CommRing R] {n : ℕ}

variable {R}

/-! ### Base change of matrix flags -/

/-- Equal invertible matrix frames define the same full flag independently of determinant
certificates. -/
theorem matrixFlag_congr {A : Type u} [CommRing A] {g g' : Matrix (Fin n) (Fin n) A}
    (h : g = g') (hg : IsUnit g.det) (hg' : IsUnit g'.det) :
    matrixFlag g hg = matrixFlag g' hg' := by
  subst h
  rfl

/-- The flag of an invertible matrix commutes with scalar extension of its entries. -/
theorem matrixFlag_map {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (g : Matrix (Fin n) (Fin n) A) (hg : IsUnit g.det)
    (hg' : IsUnit (g.map (algebraMap A B)).det) :
    coordinateRingFlagBaseChange (B := B) (matrixFlag g hg) =
      matrixFlag (g.map (algebraMap A B)) hg' := by
  apply RingFlag.ext
  intro j
  rw [coordinateRingFlagBaseChange_step, CoordinateGrassmannian.baseChange_submodule,
    matrixFlag_step, matrixFlag_step, stdSpan, stdSpan, Submodule.map_span, Submodule.map_span,
    Submodule.baseChange_span, Submodule.map_span]
  simp only [Set.image_image]
  congr 1
  apply Set.image_congr
  intro i _
  funext r
  simp [Matrix.toLin'_apply, Pi.basisFun_apply,
    TensorProduct.piScalarRight_apply, Algebra.smul_def]

/-! ### Maps out of the chart ring of a big cell -/

variable (v : Equiv.Perm (Fin n))

variable (R) in
/-- The adapted matrix `ẇ u` of the universal flag of the big cell chart. -/
abbrev bigCellUniversalMatrix : Matrix (Fin n) (Fin n) (bigCellRing R v) :=
  bigCellMatrix (inBigCell_bigCellUniversalFlag R v)

/-- Applying a ring homomorphism to a permutation frame gives the same permutation frame over
the target ring. -/
theorem permMatrix_map {A B F : Type*} [CommRing A] [CommRing B] [FunLike F A B]
    [RingHomClass F A B] (f : F) :
    (v.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) A).map f = v.symm.toPEquiv.toMatrix := by
  ext i j
  simp only [Matrix.map_apply, PEquiv.toMatrix_apply]
  split_ifs <;> simp

/-- A ring homomorphism sends an invertible matrix determinant to an invertible determinant. -/
theorem isUnit_det_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {g : Matrix (Fin n) (Fin n) A} (hg : IsUnit g.det) : IsUnit (g.map f).det :=
  isUnit_det_map_ringHom f hg

/-- Evaluation by an algebra homomorphism preserves invertibility of a matrix determinant. -/
theorem isUnit_det_map_algHom {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) {g : Matrix (Fin n) (Fin n) A} (hg : IsUnit g.det) : IsUnit (g.map f).det :=
  isUnit_det_map_ringHom f.toRingHom hg

/-- Successive entrywise algebra evaluations of a matrix agree with evaluation by their
composite. -/
theorem map_map_algHom {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra R A]
    [Algebra R B] [Algebra R C] (M : Matrix (Fin n) (Fin n) A) (f : A →ₐ[R] B) (g : B →ₐ[R] C) :
    (M.map f).map g = M.map (g.comp f) :=
  Matrix.map_map

/-- Algebra evaluation of matrix entries preserves upper triangularity. -/
theorem blockTriangular_map_algHom {A B : Type*} [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] {M : Matrix (Fin n) (Fin n) A} (hM : M.BlockTriangular id) (f : A →ₐ[R] B) :
    (M.map f).BlockTriangular id :=
  blockTriangular_map hM f.toRingHom

/-- Algebra evaluation preserves lower triangular matrices with diagonal entries one. -/
theorem isLowerUnitriangular_map_algHom {A B : Type u} [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] {M : Matrix (Fin n) (Fin n) A} (hM : IsLowerUnitriangular M) (f : A →ₐ[R] B) :
    IsLowerUnitriangular (M.map f) :=
  hM.map f.toRingHom

/-- A matrix of the form `ẇ u b` (`u` lower unitriangular, `b` invertible upper triangular)
gives a flag in the big cell of `v`. -/
theorem inBigCell_matrixFlag_of_eq {A : Type u} [CommRing A] {g u b : Matrix (Fin n) (Fin n) A}
    (hu : IsLowerUnitriangular u) (hb : IsUnit b.det) (hup : b.BlockTriangular id)
    (h : g = (v.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) A) * u * b) (hg : IsUnit g.det) :
    InBigCell v (matrixFlag g hg) := by
  subst h
  rw [matrixFlag_mul_of_upper _ _ (isUnit_det_perm_mul v hu) hg hb hup]
  exact inBigCell_matrixFlag_perm_mul v hu

/-- Restricting the universal chart point along `a` classifies the flag of `W.map a`. -/
theorem spec_map_comp_bigCellChart {A : Type u} [CommRing A] [Algebra R A]
    (a : bigCellRing R v →ₐ[R] A) :
    Spec.map (CommRingCat.ofHom a.toRingHom) ≫ bigCellChart R v =
      FlagScheme.ofRingFlag R (matrixFlag ((bigCellUniversalMatrix R v).map a)
        (isUnit_det_map a.toRingHom (isUnit_det_bigCellMatrix _))) := by
  let : Algebra (bigCellRing R v) A := a.toRingHom.toAlgebra
  have : IsScalarTower R (bigCellRing R v) A := IsScalarTower.of_algHom a
  have e : FlagScheme.ofRingFlag R (bigCellUniversalFlag R v) =
      FlagScheme.ofRingFlag R (matrixFlag (bigCellUniversalMatrix R v)
        (isUnit_det_bigCellMatrix _)) := by
    rw [matrixFlag_bigCellMatrix]
  rw [bigCellChart_eq_ofRingFlag, e]
  change Spec.map (CommRingCat.ofHom (algebraMap (bigCellRing R v) A)) ≫ _ = _
  rw [FlagScheme.ofRingFlag_baseChange, matrixFlag_map _ _
    (isUnit_det_map a.toRingHom (isUnit_det_bigCellMatrix _))]
  rfl

/-- An `R`-algebra map out of the chart ring is determined by the image of the universal
adapted matrix. -/
theorem bigCellRing_algHom_ext {A : Type u} [CommRing A] [Algebra R A]
    {a a' : bigCellRing R v →ₐ[R] A}
    (h : (bigCellUniversalMatrix R v).map a = (bigCellUniversalMatrix R v).map a') : a = a' := by
  have h1 : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ bigCellChart R v =
      Spec.map (CommRingCat.ofHom a'.toRingHom) ≫ bigCellChart R v := by
    rw [spec_map_comp_bigCellChart, spec_map_comp_bigCellChart]
    congr 1
    exact matrixFlag_congr h _ _
  have h2 := Spec.map_injective ((cancel_mono (bigCellChart R v)).mp h1)
  apply AlgHom.toRingHom_injective
  exact CommRingCat.hom_ext_iff.mp h2

/-- The universal adapted matrix maps to the adapted matrix of the classified flag. -/
theorem map_bigCellPoint {A : Type u} [CommRing A] [Algebra R A] {P : CoordinateFlag A n}
    (hP : InBigCell v P) :
    (bigCellUniversalMatrix R v).map (bigCellPoint R hP) = bigCellMatrix hP := by
  obtain ⟨u, hu, he⟩ := bigCellMatrix_eq_perm_mul (inBigCell_bigCellUniversalFlag R v)
  have hu' := isLowerUnitriangular_map_algHom hu (bigCellPoint R hP)
  have hW : (bigCellUniversalMatrix R v).map (bigCellPoint R hP) =
      (v.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) A) * u.map (bigCellPoint R hP) := by
    rw [bigCellUniversalMatrix, he, map_mul_algHom, permMatrix_map]
  rw [hW]
  refine (bigCellMatrix_eq_of_perm_mul hP hu' ?_).symm
  apply FlagScheme.ofRingFlag_injective (R := R)
  rw [← spec_bigCellPoint_bigCellChart hP, spec_map_comp_bigCellChart]
  congr 1
  exact matrixFlag_congr hW.symm _ _

end FlagVarieties
