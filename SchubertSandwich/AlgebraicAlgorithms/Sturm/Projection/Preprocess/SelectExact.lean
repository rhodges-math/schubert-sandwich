import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Preprocess.Select
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Preprocess.Exact

/-! # Exact endpoint selection after the projected degree scans -/

namespace RelativizedClasses

open PolynomialSystems Polynomial

/-- The matching record selects its own word, and the zero root has no matching record. -/
theorem sturmPreprocessSelect_exact {R : Type*} [CommRing R] (f : R →+* ℝ) (p g : Polynomial R)
    (S : LayerSchedule) {e q : ℕ} (base columnStart : ℕ)
    (endpointBit : ℕ → ℕ → ℕ) (input : Fin S.literalCount → Bool) (bit : Fin (2 ^ q))
    (hFit : p.map f ≠ 0 → (SymbolicSturmRow.tarskiTags (p.map f) (g.map f)).Fits (2 ^ e))
    (hSign : ∀ site : SturmProjectionSite (2 ^ e), SturmProjectionSignAt (S.contents input
      S.depth) base
      (columnStart + ((sturmProjectionSiteOrdinal (2 ^ e)).index site).val)
      (SignType.sign (f (sturmProjectionColumn p g site))))
    (value : Bool) (hEndpoint : ∀ hp : p.map f ≠ 0,
      let k := sturmPreprocessKeyOfTags (p.map f) (g.map f) (hFit hp)
      S.contents input S.depth (endpointBit (sturmPreprocessKeyAddress k).val bit.val) = value) :
    (sturmPreprocessSelect S e q base columnStart endpointBit).circuit.eval input bit =
      if p.map f ≠ 0 then value else false := by
  let read := S.contents input S.depth
  let present := fun (a : SturmPreprocessKey e) => sturmPreprocessPresent base columnStart a read
  have hData (a : SturmPreprocessKey e) : SturmPreprocessColumnData f p g a (present a) :=
    sturmPreprocessPresent_data f p g base columnStart a read hSign
  refine (sturmPreprocessSelect_eval S e q base columnStart endpointBit input bit).trans ?_
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  by_cases hp : p.map f ≠ 0
  · rw [ite_eq_left hp]
    let k := sturmPreprocessKeyOfTags (p.map f) (g.map f) (hFit hp)
    let i := sturmPreprocessKeyAddress k
    have hAt : read (endpointBit i.val bit.val) = value := hEndpoint hp
    constructor
    · rintro ⟨j, hs, hw⟩
      have he : sturmPreprocessKeyAt e j = k :=
        sturmPreprocessAccept_key f p g _ _ hp (hFit hp) (hData _) hs
      have hj : j = i := by
        rw [← sturmPreprocessKeyAddress_at j, he]
      exact hAt.symm.trans (hj ▸ hw)
    · intro hv
      refine ⟨i, ?_, hAt.trans hv⟩
      rw [show sturmPreprocessKeyAt e i = k from sturmPreprocessKeyAt_address k]
      exact sturmPreprocessAccept_keyOfTags f p g (present k) hp (hFit hp) (hData k)
  · rw [ite_eq_right hp]
    constructor
    · rintro ⟨j, hs, _⟩
      exact (hp (sturmPreprocessAccept_not_rootZero f p g _ _ (hData (sturmPreprocessKeyAt
        e j)) hs)).elim
    · exact fun he => (Bool.false_ne_true he).elim

end RelativizedClasses
