import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Preprocess.Later

/-! # The specialization is the unique accepted tag record -/

namespace RelativizedClasses

open PolynomialSystems Polynomial

variable {R : Type*} [CommRing R] (f : R →+* ℝ) (p g : Polynomial R)
variable {e : ℕ} (key : SturmPreprocessKey e) (present : Fin 8 → Fin (2 ^ e) → Bool)

/-- Any passing key for the true projected column data is the specialized preprocessing key. -/
theorem sturmPreprocessAccept_key (hp : p.map f ≠ 0)
    (hFit : (SymbolicSturmRow.tarskiTags (p.map f) (g.map f)).Fits (2 ^ e))
    (hData : SturmPreprocessColumnData f p g key present)
    (h : SturmPreprocessAccept key present) :
    key = sturmPreprocessKeyOfTags (p.map f) (g.map f) hFit := by
  have hRoot := (sturmPreprocessRoot_spec f p g key present hFit.1 hData).mp h.root
  have hDer := (sturmPreprocessDerivative_spec f p g key present hFit.2.1 hData).mp h.derivative
  have hTest := (sturmPreprocessTest_spec f p g key present hFit.2.2.2.2.1 hData).mp h.test
  have hRep := (sturmPreprocessRepeated_spec f p g key present hData hp hRoot.1 hDer.1
    hDer.2).mp h.repeated
  have hSF := specialize_sturmPreprocessSquarefree f p key hp hRoot.1 hDer.1 hRep
  have hS := (sturmPreprocessSquarefree_spec f p g key present hData hp hFit.2.2.2.1 hSF).mp
    h.squarefree
  have hC := (sturmPreprocessCommon_spec f p g key present hData hp hSF hS hTest.1 hTest.2).mp
    h.common
  have hFirst := specialize_sturmPreprocessFirst f p g key hp hSF hS hTest.1 hC
  have hA := (sturmPreprocessFirst_spec f p g key present hData hp hFit.2.2.2.2.2.2.1
    hFirst).mp h.first
  have hD := (sturmPreprocessDividend_spec f p g key present hData hFit.2.2.2.2.2.2.2 hFirst).mp
    h.dividend
  apply Prod.ext
  · apply Prod.ext
    · funext j
      apply Fin.ext
      fin_cases j
      · exact hRoot.1
      · exact hDer.1
      · exact hRep
      · exact hS
      · exact hTest.1
      · exact hC
      · exact hA
      · exact hD.1
    · exact hD.2
  · exact Prod.ext hDer.2 hTest.2

/-- The specialized preprocessing key passes all checks on its projected column data. -/
theorem sturmPreprocessAccept_keyOfTags (hp : p.map f ≠ 0)
    (hFit : (SymbolicSturmRow.tarskiTags (p.map f) (g.map f)).Fits (2 ^ e))
    (hData : SturmPreprocessColumnData f p g (sturmPreprocessKeyOfTags (p.map f) (g.map f)
      hFit) present) :
    SturmPreprocessAccept (sturmPreprocessKeyOfTags (p.map f) (g.map f) hFit) present := by
  let key := sturmPreprocessKeyOfTags (p.map f) (g.map f) hFit
  have hRoot : (key.1.1 0).val = (p.map f).natDegree := rfl
  have hDer : (key.1.1 1).val = (p.map f).derivative.natDegree := rfl
  have hFlagD : key.2.1 = decide ((p.map f).derivative = 0) := rfl
  have hRep : (key.1.1 2).val = (EuclideanDomain.gcd (p.map f) (p.map f).derivative).natDegree
    := rfl
  have hS : (key.1.1 3).val = (determinantSquarefreePart (p.map f)).natDegree := rfl
  have hTest : (key.1.1 4).val = (g.map f).natDegree := rfl
  have hFlagG : key.2.2 = decide (g.map f = 0) := rfl
  have hC : (key.1.1 5).val = (EuclideanDomain.gcd (determinantSquarefreePart (p.map f))
    (g.map f)).natDegree := rfl
  have hSF := specialize_sturmPreprocessSquarefree f p key hp hRoot hDer hRep
  have hFirst := specialize_sturmPreprocessFirst f p g key hp hSF hS hTest hC
  exact
    ⟨(sturmPreprocessRoot_spec f p g key present hFit.1 hData).mpr ⟨hRoot, hp⟩,
      (sturmPreprocessDerivative_spec f p g key present hFit.2.1 hData).mpr ⟨hDer, hFlagD⟩,
      (sturmPreprocessRepeated_spec f p g key present hData hp hRoot hDer hFlagD).mpr hRep,
      (sturmPreprocessSquarefree_spec f p g key present hData hp hFit.2.2.2.1 hSF).mpr hS,
      (sturmPreprocessTest_spec f p g key present hFit.2.2.2.2.1 hData).mpr ⟨hTest, hFlagG⟩,
      (sturmPreprocessCommon_spec f p g key present hData hp hSF hS hTest hFlagG).mpr hC,
      (sturmPreprocessFirst_spec f p g key present hData hp hFit.2.2.2.2.2.2.1 hFirst).mpr rfl,
      (sturmPreprocessDividend_spec f p g key present hData hFit.2.2.2.2.2.2.2 hFirst).mpr ⟨rfl,
        rfl⟩⟩

end RelativizedClasses
