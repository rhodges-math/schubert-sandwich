import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Construction.AugmentedColumns
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.ReadLocalLayout
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.ReadPivots

/-! # Route one of the thirteen augmented Sturm projection sites -/

namespace RelativizedClasses

open PolynomialSystems

/-- The degrees are given as numerical addresses, independent of the arithmetic word exponent. -/
structure SturmSiteFields where
  /-- The degree and zero tests for the query preprocessing stages. -/
  tags : SymbolicSturmRow.TarskiTags
  /-- The left polynomial degree in the selected Sturm arm. -/
  armLeft : ℕ
  /-- The right polynomial degree in the selected Sturm arm. -/
  armRight : ℕ
  /-- The first index in the addressed coefficient or local sign test. -/
  firstPosition : ℕ
  /-- The second index for a local leading-sign test. -/
  secondPosition : ℕ
  /-- The third index for a local leading-sign test. -/
  thirdPosition : ℕ
  /-- Whether the second polynomial in the selected common-factor test is zero. -/
  secondZero : Bool

/-- The physical site receives the degree tags of the logical projection column. -/
def SturmSiteFields.ofSite {cap : ℕ} (site : SturmProjectionSite cap) : SturmSiteFields :=
  ⟨site.1.tags, (site.2.1 0).val, (site.2.1 1).val, (site.2.2.2.1 0).val,
    (site.2.2.2.1 1).val, (site.2.2.2.1 2).val, site.2.2.2.2⟩

/-- The seven symbolic rows agree with the prepared row packet's logical order. -/
noncomputable def sturmSiteSymbolicRows {R : Type*} [CommRing R]
    (p r : Polynomial R) (tags : SymbolicSturmRow.TarskiTags) : Fin 7 → SymbolicSturmRow R :=
  let a := SymbolicSturmRow.ofPolynomial p
  let b := SymbolicSturmRow.ofPolynomial r
  let squarefree := a.squarefree tags.rootDegree tags.derivativeDegree tags.repeatedDegree
  let first := a.tarskiFirst b tags
  ![a, a.derivative, b, squarefree, first, first.derivative.mul b, a.tarskiSecond b tags]

/-- A direct site only gathers one already computed numerator prefix. -/
abbrev sturmSiteDirectSchedule (S : LayerSchedule) (q index : ℕ) (row : SturmRowPrefixLayout) :
    LayerSchedule :=
  S.routeInto (bitSource (2 ^ q * 2 ^ q))
    (fun j => .copy (row.numerator + index * row.stride + j))

/-- Each site uses only the necessary arithmetic on the already prepared rows. -/
def sturmSiteDispatchWorker (S : LayerSchedule) (q count ec width : ℕ)
    (site : SturmSiteFields) (rows : Fin 7 → SturmRowPrefixLayout) (kind : ℕ) : LayerSchedule :=
  let direct := fun i => sturmSiteDirectSchedule S q site.firstPosition (rows i)
  let common := fun m n i j => sturmSitePivotSchedule S q count ec width m n site.firstPosition
    true site.secondZero (rows i) (rows j)
  match kind with
  | 0 => direct 0
  | 1 => direct 1
  | 2 => direct 2
  | 3 => common site.tags.rootDegree site.tags.derivativeDegree 0 1
  | 4 => direct 3
  | 5 => common site.tags.squarefreeDegree site.tags.testDegree 3 2
  | 6 => direct 4
  | 7 => direct 5
  | 8 => direct 6
  | 9 => sturmSitePivotSchedule S q count ec width site.armLeft site.armRight site.firstPosition
      false false (rows 4) (rows 6)
  | 10 => sturmSiteCoefficientSign S q site.armLeft (rows 4)
  | 11 => sturmSiteCoefficientSign S q site.armRight (rows 6)
  | _ + 12 => sturmSiteLocalSchedule S q count ec width site.armLeft site.armRight
    site.firstPosition
      site.secondPosition site.thirdPosition (rows 4) (rows 6)

/-- Every operation takes its literals from the given prepared row frame. -/
theorem sturmSiteDispatchWorker_literalCount (S : LayerSchedule) (q count ec width : ℕ)
    (site : SturmSiteFields) (rows : Fin 7 → SturmRowPrefixLayout) (kind : ℕ) :
    (sturmSiteDispatchWorker S q count ec width site rows kind).literalCount = S.literalCount := by
  unfold sturmSiteDispatchWorker
  split <;> rfl

/-- Every site exposes the common input length of the prepared row packet. -/
def sturmSiteDispatchSchedule (S : LayerSchedule) (q count ec width : ℕ)
    (site : SturmSiteFields) (rows : Fin 7 → SturmRowPrefixLayout) (kind : ℕ) : LayerSchedule :=
  (sturmSiteDispatchWorker S q count ec width site rows kind).withInputCount S.literalCount
    (sturmSiteDispatchWorker_literalCount S q count ec width site rows kind)

end RelativizedClasses
