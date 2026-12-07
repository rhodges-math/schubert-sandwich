import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Preprocess.SelectExact
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.CompactTarskiFrame

/-! # Run all bounded tag choices and select the exact endpoint result -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-- Speculative endpoint words share a prior sign row, and only one word can contribute. -/
def sturmGuardedCompactTarskiQuery (S : LayerSchedule) (e q base columnStart : ℕ)
    (columns : ℕ → ℕ → SturmEndpointColumns) : LayerSchedule :=
  let count := sturmPreprocessKeyExponent e
  let W := sturmCompactQueryWordBank (bitSource S.width) e q count base columns
  let F := sturmCompactQueryWordFrame S e q count base columns
  sturmPreprocessSelect F e q (W.width + base) columnStart (fun key bit => key * 2 ^ q + bit)

/-- With the prescribed projection signs and fitted degree tags, the selected circuit returns the
determinant Tarski query and returns zero if the parameter polynomial specializes to zero. -/
theorem sturmGuardedCompactTarskiQuery_eval {R : Type*} [CommRing R] (f : R →+* ℝ)
    (p g : Polynomial R)
    (S : LayerSchedule) {e q : ℕ} (base columnStart : ℕ)
    (columns : ℕ → ℕ → SturmEndpointColumns)
    (input : Fin S.literalCount → Bool) (bit : Fin (2 ^ q))
    (hFit : p.map f ≠ 0 → (SymbolicSturmRow.tarskiTags (p.map f) (g.map f)).Fits (2 ^ e))
    (hSign : ∀ site : SturmProjectionSite (2 ^ e), SturmProjectionSignAt (S.contents input
      S.depth) base
      (columnStart + ((sturmProjectionSiteOrdinal (2 ^ e)).index site).val)
      (SignType.sign (f (sturmProjectionColumn p g site))))
    (hEndpoint : ∀ hp : p.map f ≠ 0,
      let a := SymbolicSturmRow.ofPolynomial p
      let b := SymbolicSturmRow.ofPolynomial g
      let tags := SymbolicSturmRow.tarskiTags (p.map f) (g.map f)
      let left := a.tarskiFirst b tags
      let right := a.tarskiSecond b tags
      let key := sturmPreprocessKeyOfTags (p.map f) (g.map f) (hFit hp)
      ((left.specialize f).natDegree < 2 ^ e ∧ (right.specialize f).natDegree < 2 ^ e) ∧
        ∀ arm : Fin (2 ^ (e + e)), SturmEndpointSignReads f left right (arm.val / 2 ^ e)
          (arm.val % 2 ^ e)
          (2 ^ e) (columns (sturmPreprocessKeyAddress key).val arm.val) (S.contents input
            S.depth) base) :
    (sturmGuardedCompactTarskiQuery S e q base columnStart columns).circuit.eval input bit =
      if p.map f ≠ 0 then modularBit (determinantRealQuery (p.map f) (g.map f) : ZMod (2 ^
        (2 ^ q))) bit
      else false := by
  let count := sturmPreprocessKeyExponent e
  let W := sturmCompactQueryWordBank (bitSource S.width) e q count base columns
  let F := sturmCompactQueryWordFrame S e q count base columns
  let keep (j : ℕ) := sturmCompactQueryWordFrame_retained S e q count base columns input j
  refine sturmPreprocessSelect_exact f p g F (W.width + base) columnStart (fun key b =>
    key * 2 ^ q + b)
    input bit hFit (fun site => (hSign site).shifted keep) _ ?_
  intro hp key
  let a := SymbolicSturmRow.ofPolynomial p
  let b := SymbolicSturmRow.ofPolynomial g
  let addr := sturmPreprocessKeyAddress key
  have hA : a.specialize f = p.map f := SymbolicSturmRow.specialize_ofPolynomial f p
  have hB : b.specialize f = g.map f := SymbolicSturmRow.specialize_ofPolynomial f g
  have hA' : f a.denominator ≠ 0 := by simp [a, SymbolicSturmRow.ofPolynomial]
  have hB' : f b.denominator ≠ 0 := by simp [b, SymbolicSturmRow.ofPolynomial]
  have hP : a.specialize f ≠ 0 := hA.symm ▸ hp
  have he := sturmCompactQueryWordFrame_tarskiRead f a b hA' hB' hP S e q count base columns
    input addr bit
  simp only [hA, hB] at he
  obtain ⟨⟨hLeft, hRight⟩, hArms⟩ := hEndpoint hp
  exact he hArms hLeft hRight

/-- Compute the instructions for the speculative degree circuits and their preprocessing guards from
the indexed projection columns. -/
theorem sturmGuardedCompactTarskiQueryDirectory {S : List Bool → LayerSchedule}
    (hS : LayerDirectory S)
    {e q base columnStart : List Bool → ℕ} (he : UnaryFn e) (hq : UnaryFn q)
    (hb : DirectoryNat base) (hc : DirectoryNat columnStart)
    {columns : List Bool → ℕ → ℕ → SturmEndpointColumns} (hC : SturmIndexedQueryColumns columns) :
    LayerDirectory (fun x => sturmGuardedCompactTarskiQuery (S x) (e x) (q x) (base x) (columnStart
      x) (columns x)) := by
  let count := (he.mul (.const 8)).add (.const 3)
  let W := sturmCompactQueryWordBankDirectory (LayerDirectory.source hS.width) he hq count hb hC
  let F := sturmCompactQueryWordFrameDirectory hS he hq count hb hC
  exact sturmPreprocessSelectDirectory F he hq (W.width.add hb) hc
    (fun hs hk hi => (hk.mul ((DirectoryNat.twoPow hq).comp hs)).add hi)

end RelativizedClasses
