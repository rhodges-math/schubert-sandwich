import SchubertSandwich.SchubertIntersections.ChartCriticalFunction
import SchubertSandwich.SchubertIntersections.IncidenceImages
import SchubertSandwich.SchubertIntersections.CellEmbedding

/-!
# Evaluation of regular adapted frames at complex points

Global regular matrices evaluate to the matrices classified by their complex
points. On each existing pivot-chart section this is exactly the carried
adapted matrix, rather than an independently chosen representative.
-/

noncomputable section

namespace SchubertIntersections.AlgebraicIncidence

open AlgebraicGeometry CategoryTheory FlagVarieties
open FlagVarieties.Foundations.QuotientCharts

/-- Evaluate a global section at a specified complex rational point. -/
def pointEvaluation {X : Scheme} (q : Spec (CommRingCat.of ℂ) ⟶ X) : Γ(X, ⊤) →+* ℂ :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom.comp q.appTop.hom

/-- A point over the specified complex scalar structure evaluates constant sections correctly. -/
theorem pointEvaluation_scalar {X : Scheme} (q : Spec (CommRingCat.of ℂ) ⟶ X)
    (s : X ⟶ Spec (CommRingCat.of ℂ)) (hs : q ≫ s = 𝟙 _) :
    (pointEvaluation q).comp (s.appTop.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom) = RingHom.id ℂ := by
  ext a
  have happ : s.appTop ≫ q.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, hs, Scheme.Hom.id_appTop]
  have h : q.appTop.hom.comp s.appTop.hom = RingHom.id _ :=
    congrArg CommRingCat.Hom.hom happ
  have hx := congrArg (fun f => f ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom a)) h
  change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom
    (q.appTop.hom (s.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom a))) = a
  exact (congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom hx).trans
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.apply_symm_apply a)

/-- A point over a coefficient homomorphism evaluates its scalar sections by that map. -/
theorem pointEvaluation_scalar_map {R : Type} [CommRing R] {X : Scheme}
    (q : Spec (CommRingCat.of ℂ) ⟶ X) (s : X ⟶ Spec (CommRingCat.of R))
    (f : R →+* ℂ) (hs : q ≫ s = Spec.map (CommRingCat.ofHom f)) :
    (pointEvaluation q).comp (s.appTop.hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom) = f := by
  have hcat : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ s.appTop ≫ q.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom = CommRingCat.ofHom f := by
    rw [← Category.assoc s.appTop q.appTop (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom,
      ← Scheme.Hom.comp_appTop, hs, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  exact congrArg CommRingCat.Hom.hom hcat

/-- A regular section vanishes at a complex rational point exactly when its evaluation is zero. -/
theorem point_mem_zeroLocus_singleton {X : Scheme} (q : Spec (CommRingCat.of ℂ) ⟶ X)
    (f : Γ(X, ⊤)) :
    q (IsLocalRing.closedPoint ℂ) ∈ X.zeroLocus {f} ↔ pointEvaluation q f = 0 := by
  rw [Scheme.zeroLocus_singleton, Set.mem_compl_iff]
  have hpre : q (IsLocalRing.closedPoint ℂ) ∈ X.basicOpen f ↔
      IsLocalRing.closedPoint ℂ ∈ (Spec (CommRingCat.of ℂ)).basicOpen (q.appTop f) := by
    change IsLocalRing.closedPoint ℂ ∈ q ⁻¹ᵁ X.basicOpen f ↔ _
    rw [Scheme.preimage_basicOpen_top]
  have haff : IsLocalRing.closedPoint ℂ ∈
      (Spec (CommRingCat.of ℂ)).basicOpen (q.appTop f) ↔ pointEvaluation q f ≠ 0 := by
    rw [basicOpen_eq_of_affine']
    have hpoint : IsLocalRing.closedPoint ℂ = (⊥ : PrimeSpectrum ℂ) := Subsingleton.elim _ _
    rw [hpoint]
    rfl
  exact (not_congr (hpre.trans haff)).trans not_not

/-- A regular matrix at its classified general-linear point is the specified matrix. -/
theorem regularMatrixOfMorphism_glPoint {R : Type} [CommRing R] [Algebra R ℂ]
    {n : ℕ} (k : GLCoord R n →ₐ[R] ℂ) :
    (regularMatrixOfMorphism (GLScheme.point R n k)).map
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom = (genericMatrix R n).map k := by
  ext i j
  change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
    ((GLScheme.point R n k).appTop (glCoordToGlobal R n (genericMatrix R n i j))) =
      k (genericMatrix R n i j)
  rw [point_appTop_glCoordToGlobal]
  exact (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.apply_symm_apply _

/-- Evaluation of a pulled-back regular matrix agrees with evaluation at the composite point. -/
theorem map_regularMatrixOfMorphism_point {R : Type} [CommRing R] {n : ℕ} {X : Scheme}
    (q : Spec (CommRingCat.of ℂ) ⟶ X) (f : X ⟶ GLScheme R n) :
    (regularMatrixOfMorphism f).map (pointEvaluation q) =
      (regularMatrixOfMorphism (q ≫ f)).map
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom := by
  rw [regularMatrixOfMorphism_comp]
  rfl

/-- If a rational point factors through a specified point,
their regular matrices evaluate equally. -/
theorem pointEvaluation_regularMatrix_comp {R : Type} [CommRing R] {n : ℕ} {X Y : Scheme}
    (q : Spec (CommRingCat.of ℂ) ⟶ X) (f : X ⟶ Y)
    (r : Spec (CommRingCat.of ℂ) ⟶ Y) (h : q ≫ f = r) (g : Y ⟶ GLScheme R n) :
    (regularMatrixOfMorphism (f ≫ g)).map (pointEvaluation q) =
      (regularMatrixOfMorphism g).map (pointEvaluation r) := by
  calc
    _ = (regularMatrixOfMorphism (q ≫ (f ≫ g))).map
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom :=
      map_regularMatrixOfMorphism_point q (f ≫ g)
    _ = (regularMatrixOfMorphism (r ≫ g)).map
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom := by rw [← Category.assoc, h]
    _ = _ := (map_regularMatrixOfMorphism_point r g).symm

/-- The pivot-chart section evaluated at its classified flag is the adapted frame. -/
theorem bigCellSection_point {R : Type} [CommRing R] [Algebra R ℂ]
    {n : ℕ} {v : Equiv.Perm (Fin n)}
    {P : CoordinateFlag ℂ n} (hP : InBigCell v P) :
    Spec.map (CommRingCat.ofHom (bigCellPoint R hP).toRingHom) ≫ bigCellSection R v =
      GLScheme.point R n (glPointOfMatrix R (bigCellMatrix hP)
        (isUnit_det_bigCellMatrix hP)) := by
  let k := glPointOfMatrix R (bigCellUniversalMatrix R v)
    (isUnit_det_bigCellMatrix (inBigCell_bigCellUniversalFlag R v))
  have hk : (bigCellPoint R hP).comp k =
      glPointOfMatrix R (bigCellMatrix hP) (isUnit_det_bigCellMatrix hP) := by
    apply genericMatrix_algHom_ext
    calc
      (genericMatrix R n).map ((bigCellPoint R hP).comp k) =
          ((genericMatrix R n).map k).map (bigCellPoint R hP) := by rw [Matrix.map_map]; rfl
      _ = bigCellMatrix hP := by rw [genericMatrix_map_glPointOfMatrix, map_bigCellPoint]
      _ = _ := (genericMatrix_map_glPointOfMatrix R _ _).symm
  change Spec.map (CommRingCat.ofHom (bigCellPoint R hP).toRingHom) ≫
      (Spec.map (CommRingCat.ofHom k.toRingHom) ≫
        (TauCeti.GeneralLinear.groupSchemeSpecIso R n).inv) = _
  rw [← Category.assoc, ← Spec.map_comp]
  change GLScheme.point R n ((bigCellPoint R hP).comp k) = _
  rw [hk]

/-- Regular matrices on a chart section evaluate to the carried adapted matrix. -/
theorem pointEvaluation_regularMatrix_section {R : Type} [CommRing R] [Algebra R ℂ]
    {n : ℕ} {v : Equiv.Perm (Fin n)}
    {P : CoordinateFlag ℂ n} (hP : InBigCell v P) :
    (regularMatrixOfMorphism (bigCellSection R v)).map
      (pointEvaluation (Spec.map (CommRingCat.ofHom (bigCellPoint R hP).toRingHom))) =
        bigCellMatrix hP := by
  let q : Spec (CommRingCat.of ℂ) ⟶ bigCellChartScheme R v :=
    Spec.map (CommRingCat.ofHom (bigCellPoint R hP).toRingHom)
  have h := map_regularMatrixOfMorphism_point (X := bigCellChartScheme R v) q
    (bigCellSection R v)
  apply h.trans
  rw [show q ≫ bigCellSection R v = _ from bigCellSection_point hP,
    regularMatrixOfMorphism_glPoint, genericMatrix_map_glPointOfMatrix]

end SchubertIntersections.AlgebraicIncidence
