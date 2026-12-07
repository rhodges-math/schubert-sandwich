import SchubertSandwich.SchubertIntersections.PluckerPencilTopology
import SchubertSandwich.SchubertIntersections.PluckerProjectionCharts
import SchubertSandwich.SchubertIntersections.MatrixPairCoordinates

/-! # Transport of a polynomial scalar chart to a Schubert pencil

A chart of the incidence space and its affine coordinates have the same
fixed-matrix pencil section. Restriction of their open embeddings transports
the regular polynomial scalar chart to the geometric pencil projection.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Topology
open scoped Classical

/-- Compatible open incidence and polynomial charts give a local scalar chart on the pencil. -/
theorem pencilChart_point_regular {n : ℕ} {σ C : Type*} [Fintype σ] [TopologicalSpace C]
    (u v w a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (p : σ → MvPolynomial σ ℂ)
    (e : (σ → ℂ) ≃L[ℂ] ((MatrixPairIndex n → ℂ) × ℂ) × ℂ)
    (j : C → σ → ℂ) (i : C → schubertIncidence u v w × ℂ)
    (hj : IsOpenEmbedding j) (hi : IsOpenEmbedding i)
    (hparams : ∀ c, (e (PolynomialSystems.systemEval p (j c))).1.1 =
      matrixPairEntries ((i c).1.val.2.1.val, (i c).1.val.2.2.val))
    (hscalar : ∀ c, (e (PolynomialSystems.systemEval p (j c))).2 = (i c).2)
    (hzero : ∀ c, (i c).1.val.2 = gh →
      ((e (PolynomialSystems.systemEval p (j c))).1.2 = 0 ↔
        (i c).1.val.1 ∈ pluckerPencilSet a b cut (gh.1⁻¹).val (gh.2⁻¹).val (i c).2))
    (z : pluckerPencilSpace a b cut (gh.1⁻¹).val (gh.2⁻¹).val
      (schubertIntersectionSet u v w gh))
    (c : C) (hcz : i c =
      (pencilIncidenceHomeomorph u v w a b cut (gh.1⁻¹).val (gh.2⁻¹).val gh z).val)
    (hdet : (PolynomialSystems.systemJacobian p (j c)).det ≠ 0) :
    ∃ chart : OpenPartialHomeomorph
        (pluckerPencilSpace a b cut (gh.1⁻¹).val (gh.2⁻¹).val
          (schubertIntersectionSet u v w gh)) ℂ,
      z ∈ chart.source ∧
        pluckerPencilProjection a b cut (gh.1⁻¹).val (gh.2⁻¹).val
          (schubertIntersectionSet u v w gh) = chart := by
  let T : Set (σ → ℂ) :=
    {x | (e (PolynomialSystems.systemEval p x)).1 = (matrixPairEntries (gh.1.val, gh.2.val), 0)}
  let S : Set (schubertIncidence u v w × ℂ) :=
    {q | q.1.val.2 = gh ∧
      q.1.val.1 ∈ pluckerPencilSet a b cut (gh.1⁻¹).val (gh.2⁻¹).val q.2}
  let E := pencilIncidenceHomeomorph u v w a b cut (gh.1⁻¹).val (gh.2⁻¹).val gh
  have hpre : i ⁻¹' S = j ⁻¹' T := by
    ext d
    change ((i d).1.val.2 = gh ∧ _) ↔
      (e (PolynomialSystems.systemEval p (j d))).1 = (matrixPairEntries (gh.1.val, gh.2.val), 0)
    constructor
    · rintro ⟨hgh, hpencil⟩
      apply Prod.ext
      · rw [hparams, hgh]
      · exact (hzero d hgh).mpr hpencil
    · intro hd
      have hgh : (i d).1.val.2 = gh := by
        apply (isOpenEmbedding_generalLinearPairEntries n).injective
        change matrixPairEntries ((i d).1.val.2.1.val, (i d).1.val.2.2.val) =
          matrixPairEntries (gh.1.val, gh.2.val)
        exact (hparams d).symm.trans (congrArg Prod.fst hd)
      exact ⟨hgh, (hzero d hgh).mp (congrArg Prod.snd hd)⟩
  let R := Homeomorph.setCongr hpre
  let I : (i ⁻¹' S) → pluckerPencilSpace a b cut (gh.1⁻¹).val (gh.2⁻¹).val
      (schubertIntersectionSet u v w gh) := E.symm ∘ S.restrictPreimage i
  let J : (i ⁻¹' S) → T := T.restrictPreimage j ∘ R
  have hI : IsOpenEmbedding I := E.symm.isOpenEmbedding.comp (hi.restrictPreimage S)
  have hJ : IsOpenEmbedding J := (hj.restrictPreimage T).comp R.isOpenEmbedding
  have hlocal := polynomialPencilSection_regular p e (matrixPairEntries (gh.1.val, gh.2.val), 0)
  have hcomm : ∀ d : i ⁻¹' S,
      (e (PolynomialSystems.systemEval p (J d).val)).2 =
        pluckerPencilProjection a b cut (gh.1⁻¹).val (gh.2⁻¹).val
          (schubertIntersectionSet u v w gh) (I d) := by
    intro d
    change (e (PolynomialSystems.systemEval p (j d.val))).2 = (i d.val).2
    exact hscalar d.val
  have htransfer := pencilLocalChart_transfer J I hJ hI
    (fun d : T => (e (PolynomialSystems.systemEval p d.val)).2)
    (pluckerPencilProjection a b cut (gh.1⁻¹).val (gh.2⁻¹).val
      (schubertIntersectionSet u v w gh)) hcomm _ hlocal
  have hc : c ∈ i ⁻¹' S := by
    change i c ∈ S
    rw [hcz]
    exact (E z).property
  let d : i ⁻¹' S := ⟨c, hc⟩
  have hId : I d = z := by
    apply E.injective
    change E (E.symm _) = E z
    rw [E.apply_symm_apply]
    apply Subtype.ext
    exact hcz
  exact htransfer z ⟨d, hdet, hId⟩

end SchubertIntersections
