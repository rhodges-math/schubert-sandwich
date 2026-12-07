import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Construction.AugmentedColumns

/-! # Decode the endpoint signs of the selected Tarski branch -/

namespace RelativizedClasses

open PolynomialSystems Polynomial

private def sturmDegreeDigit {cap : ℕ} (hcap : 0 < cap) (degree : ℕ) : Fin cap :=
  ⟨degree % cap, Nat.mod_lt _ hcap⟩

private theorem sturmDegreeDigit_fin {cap : ℕ} (hcap : 0 < cap) (j : Fin cap) :
    sturmDegreeDigit hcap j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)

private def endpointSite {cap : ℕ} (tags : BoundedTarskiTags cap) (m n : Fin cap)
    (kind : Fin 13) (u v w : Fin cap) : SturmProjectionSite cap :=
  (tags, ![m, n], kind, ![u, v, w], false)

/-- A bounded degree arm can use any ordinal for its projected coefficient tests. -/
def augmentedSturmEndpointColumns {cap : ℕ} (hcap : 0 < cap)
    (column : SturmProjectionSite cap → ℕ) (tags : BoundedTarskiTags cap) (m n : Fin cap) :
    SturmEndpointColumns where
  leftNumerator j := column (endpointSite tags m n 6 (sturmDegreeDigit hcap j) m m)
  rightNumerator j := column (endpointSite tags m n 8 (sturmDegreeDigit hcap j) m m)
  pivot j := column (endpointSite tags m n 9 (sturmDegreeDigit hcap j) m m)
  leftLeading := column (endpointSite tags m n 10 m m m)
  rightLeading := column (endpointSite tags m n 11 m m m)
  localLeading u v w := column (endpointSite tags m n 12
    (sturmDegreeDigit hcap u) (sturmDegreeDigit hcap v) (sturmDegreeDigit hcap w))

/-- The appended projection columns give all signs required by an endpoint circuit. -/
theorem augmentedSturmEndpointColumns_input {R : Type*} [CommRing R] {cap base : ℕ}
    (hcap : 0 < cap) (f : R →+* ℝ) (p g : Polynomial R)
    (column : SturmProjectionSite cap → ℕ) (tags : BoundedTarskiTags cap) (m n : Fin cap)
    (read : ℕ → Bool)
    (hRead : ∀ site, SturmProjectionSignAt read base (column site)
      (SignType.sign (f (sturmProjectionColumn p g site)))) :
    let a := SymbolicSturmRow.ofPolynomial p
    let b := SymbolicSturmRow.ofPolynomial g
    SturmEndpointSignReads f (a.tarskiFirst b tags.tags) (a.tarskiSecond b tags.tags)
      m.val n.val cap (augmentedSturmEndpointColumns hcap column tags m n) read base := by
  constructor
  · intro j
    simp only [augmentedSturmEndpointColumns, sturmDegreeDigit_fin]
    exact hRead (endpointSite tags m n 6 j m m)
  · intro j
    simp only [augmentedSturmEndpointColumns, sturmDegreeDigit_fin]
    exact hRead (endpointSite tags m n 8 j m m)
  · intro j
    simp only [augmentedSturmEndpointColumns, sturmDegreeDigit_fin]
    exact hRead (endpointSite tags m n 9 j m m)
  · exact hRead (endpointSite tags m n 10 m m m)
  · exact hRead (endpointSite tags m n 11 m m m)
  · intro u v w
    simp only [augmentedSturmEndpointColumns, sturmDegreeDigit_fin]
    exact hRead (endpointSite tags m n 12 u v w)

end RelativizedClasses
