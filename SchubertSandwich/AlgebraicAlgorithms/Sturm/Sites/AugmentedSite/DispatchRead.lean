import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.DispatchDirect
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.DispatchCount
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.DispatchLocalProof
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.ReadLocalChoice

/-! # Each physical site agrees with its defining augmented coefficient polynomial -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ
private abbrev D (vars : ℕ) := mvTotalDegreeMeasure (Fin vars) ℤ
private noncomputable abbrev M (vars : ℕ) := intMagnitudeMeasure.mvCoefficients (Fin vars)

private theorem sturmSiteDispatch_prefix_first {S : LayerSchedule} {q vars base cap B W slack : ℕ}
    (h : SturmColumnPrecisionBounds q base vars cap B W slack)
    (p g : Polynomial (Coeff vars)) (site : SturmProjectionSite cap)
    (hStages : SturmColumnStages (D vars) (M vars) p g site.1 B W)
    (rows : Fin 7 → SturmRowPrefixLayout) (input : Fin S.literalCount → Bool)
    (hRows : ∀ i : Fin 7, (rows i).Reads q base (sturmColumnPrefixCount cap) (S.contents
      input S.depth)
      (sturmSiteSymbolicRows p g site.1.tags i))
    (hKind : site.2.2.1.val ≤ 4)
    (bit : Fin (2 ^ q * 2 ^ q)) :
    let count := sturmColumnPrefixCount cap
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec (sturmColumnSampleBits vars cap W base)
    let T := sturmSiteDispatchSchedule S q count ec width (SturmSiteFields.ofSite site) rows
      site.2.2.1.val
    T.contents input T.depth bit.val =
      polynomialPrefixBits (radixWordPolynomial base (sturmProjectionColumn p g site)) bit := by
  rcases site with ⟨tags, arm, kind, position, secondZero⟩
  intro count ec width T
  have hc : cap ≤ count := by unfold count sturmColumnPrefixCount; omega
  let j := (position 0).castLE hc
  change kind.val ≤ 4 at hKind
  fin_cases kind <;> try (exfalso; revert hKind; decide)
  all_goals
    dsimp only [T, sturmSiteDispatchSchedule]
    rw [LayerSchedule.withInputCount_contents]
  · exact sturmSiteDirectSchedule_prefix input (hRows 0) j bit
  · exact sturmSiteDirectSchedule_prefix input (hRows 1) j bit
  · exact sturmSiteDirectSchedule_prefix input (hRows 2) j bit
  · exact sturmSitePivotSchedule_columnPrefix h hStages.parameter hStages.derivative (tags.1 0)
      (tags.1 1)
      (position 0) true secondZero input (hRows 0) (hRows 1) bit
  · exact sturmSiteDirectSchedule_prefix input (hRows 3) j bit

private theorem sturmSiteDispatch_prefix_middle {S : LayerSchedule} {q vars base cap B W slack : ℕ}
    (h : SturmColumnPrecisionBounds q base vars cap B W slack)
    (p g : Polynomial (Coeff vars)) (site : SturmProjectionSite cap)
    (hStages : SturmColumnStages (D vars) (M vars) p g site.1 B W)
    (rows : Fin 7 → SturmRowPrefixLayout) (input : Fin S.literalCount → Bool)
    (hRows : ∀ i : Fin 7, (rows i).Reads q base (sturmColumnPrefixCount cap) (S.contents
      input S.depth)
      (sturmSiteSymbolicRows p g site.1.tags i))
    (hLo : 5 ≤ site.2.2.1.val) (hHi : site.2.2.1.val ≤ 9)
    (bit : Fin (2 ^ q * 2 ^ q)) :
    let count := sturmColumnPrefixCount cap
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec (sturmColumnSampleBits vars cap W base)
    let T := sturmSiteDispatchSchedule S q count ec width (SturmSiteFields.ofSite site) rows
      site.2.2.1.val
    T.contents input T.depth bit.val =
      polynomialPrefixBits (radixWordPolynomial base (sturmProjectionColumn p g site)) bit := by
  rcases site with ⟨tags, arm, kind, position, secondZero⟩
  intro count ec width T
  have hc : cap ≤ count := by unfold count sturmColumnPrefixCount; omega
  let j := (position 0).castLE hc
  change 5 ≤ kind.val at hLo
  change kind.val ≤ 9 at hHi
  fin_cases kind <;> try (exfalso; revert hLo hHi; decide)
  all_goals
    dsimp only [T, sturmSiteDispatchSchedule]
    rw [LayerSchedule.withInputCount_contents]
  · exact sturmSitePivotSchedule_columnPrefix h hStages.squarefree hStages.test (tags.1 3)
      (tags.1 4)
      (position 0) true secondZero input (hRows 3) (hRows 2) bit
  · exact sturmSiteDirectSchedule_prefix input (hRows 4) j bit
  · exact sturmSiteDirectSchedule_prefix input (hRows 5) j bit
  · exact sturmSiteDirectSchedule_prefix input (hRows 6) j bit
  · exact sturmSitePivotSchedule_columnPrefix h hStages.first hStages.second (arm 0) (arm 1)
      (position 0) false false input (hRows 4) (hRows 6) bit

private theorem sturmSiteDispatch_prefix_last {S : LayerSchedule} {q vars base cap B W : ℕ}
    (p g : Polynomial (Coeff vars)) (site : SturmProjectionSite cap)
    (hStages : SturmColumnStages (D vars) (M vars) p g site.1 B W)
    (rows : Fin 7 → SturmRowPrefixLayout) (input : Fin S.literalCount → Bool)
    (hRows : ∀ i : Fin 7, (rows i).Reads q base (sturmColumnPrefixCount cap) (S.contents
      input S.depth)
      (sturmSiteSymbolicRows p g site.1.tags i))
    (hKind : 10 ≤ site.2.2.1.val) (hHi : site.2.2.1.val ≤ 11)
    (bit : Fin (2 ^ q * 2 ^ q)) :
    let count := sturmColumnPrefixCount cap
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec (sturmColumnSampleBits vars cap W base)
    let T := sturmSiteDispatchSchedule S q count ec width (SturmSiteFields.ofSite site) rows
      site.2.2.1.val
    T.contents input T.depth bit.val =
      polynomialPrefixBits (radixWordPolynomial base (sturmProjectionColumn p g site)) bit := by
  rcases site with ⟨tags, arm, kind, position, secondZero⟩
  intro count ec width T
  have hc : cap ≤ count := by unfold count sturmColumnPrefixCount; omega
  let m := (arm 0).castLE hc
  let n := (arm 1).castLE hc
  change 10 ≤ kind.val at hKind
  change kind.val ≤ 11 at hHi
  fin_cases kind <;> try (exfalso; revert hKind hHi; decide)
  all_goals
    dsimp only [T, sturmSiteDispatchSchedule]
    rw [LayerSchedule.withInputCount_contents]
  · exact sturmSiteCoefficientSign_prefix input (hRows 4) m bit
  · exact sturmSiteCoefficientSign_prefix input (hRows 6) n bit

private theorem sturmSiteDispatch_prefix_localFixed {S : LayerSchedule} {q vars base cap B
    W slack : ℕ}
    (h : SturmColumnPrecisionBounds q base vars cap B W slack)
    (p g : Polynomial (Coeff vars)) (tags : BoundedTarskiTags cap) (arm : Fin 2 → Fin cap)
    (positions : Fin 3 → Fin cap) (secondZero : Bool)
    (hStages : SturmColumnStages (D vars) (M vars) p g tags B W)
    (rows : Fin 7 → SturmRowPrefixLayout) (input : Fin S.literalCount → Bool)
    (hRows : ∀ i : Fin 7, (rows i).Reads q base (sturmColumnPrefixCount cap) (S.contents
      input S.depth)
      (sturmSiteSymbolicRows p g tags.tags i))
    (bit : Fin (2 ^ q * 2 ^ q)) :
    let count := sturmColumnPrefixCount cap
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec (sturmColumnSampleBits vars cap W base)
    let site : SturmProjectionSite cap := ⟨tags, arm, 12, positions, secondZero⟩
    let F := SturmSiteFields.ofSite site
    let T := sturmSiteDispatchSchedule S q count ec width F rows 12
    T.contents input T.depth bit.val =
      polynomialPrefixBits (radixWordPolynomial base (sturmProjectionColumn p g site)) bit := by
  exact sturmSiteDispatchLocalPacked h hStages.first hStages.second tags.tags (arm 0) (arm 1)
    (positions 0) (positions 1) (positions 2) secondZero
    (hStages.endpoint (arm 0) (arm 1)) rows input (hRows 4) (hRows 6) bit

private theorem sturmSiteDispatch_prefix_local {S : LayerSchedule} {q vars base cap B W slack : ℕ}
    (h : SturmColumnPrecisionBounds q base vars cap B W slack)
    (p g : Polynomial (Coeff vars)) (site : SturmProjectionSite cap)
    (hStages : SturmColumnStages (D vars) (M vars) p g site.1 B W)
    (rows : Fin 7 → SturmRowPrefixLayout) (input : Fin S.literalCount → Bool)
    (hRows : ∀ i : Fin 7, (rows i).Reads q base (sturmColumnPrefixCount cap) (S.contents
      input S.depth)
      (sturmSiteSymbolicRows p g site.1.tags i))
    (hKind : site.2.2.1.val = 12)
    (bit : Fin (2 ^ q * 2 ^ q)) :
    let count := sturmColumnPrefixCount cap
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec (sturmColumnSampleBits vars cap W base)
    let T := sturmSiteDispatchSchedule S q count ec width (SturmSiteFields.ofSite site) rows
      site.2.2.1.val
    T.contents input T.depth bit.val =
      polynomialPrefixBits (radixWordPolynomial base (sturmProjectionColumn p g site)) bit := by
  rcases site with ⟨tags, arm, kind, positions, secondZero⟩
  change kind.val = 12 at hKind
  have hk : kind = (12 : Fin 13) := Fin.ext hKind
  subst kind
  exact sturmSiteDispatch_prefix_localFixed h p g tags arm positions secondZero hStages rows
    input hRows bit

/-- All thirteen sites compute exactly their respective symbolic coefficient prefixes. -/
theorem sturmSiteDispatchSchedule_prefix {S : LayerSchedule} {q vars base cap B W slack : ℕ}
    (h : SturmColumnPrecisionBounds q base vars cap B W slack)
    (p g : Polynomial (Coeff vars)) (site : SturmProjectionSite cap)
    (hStages : SturmColumnStages (D vars) (M vars) p g site.1 B W)
    (rows : Fin 7 → SturmRowPrefixLayout) (input : Fin S.literalCount → Bool)
    (hRows : ∀ i : Fin 7, (rows i).Reads q base (sturmColumnPrefixCount cap) (S.contents
      input S.depth)
      (sturmSiteSymbolicRows p g site.1.tags i))
    (bit : Fin (2 ^ q * 2 ^ q)) :
    let count := sturmColumnPrefixCount cap
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec (sturmColumnSampleBits vars cap W base)
    let T := sturmSiteDispatchSchedule S q count ec width (SturmSiteFields.ofSite site) rows
      site.2.2.1.val
    T.contents input T.depth bit.val =
      polynomialPrefixBits (radixWordPolynomial base (sturmProjectionColumn p g site)) bit := by
  by_cases hFirst : site.2.2.1.val ≤ 4
  · exact sturmSiteDispatch_prefix_first h p g site hStages rows input hRows hFirst bit
  by_cases hMiddle : site.2.2.1.val ≤ 9
  · exact sturmSiteDispatch_prefix_middle h p g site hStages rows input hRows (by omega) hMiddle bit
  by_cases hLocal : site.2.2.1.val = 12
  · exact sturmSiteDispatch_prefix_local h p g site hStages rows input hRows hLocal bit
  · have hBound := site.2.2.1.isLt
    exact sturmSiteDispatch_prefix_last p g site hStages rows input hRows (by omega) (by omega) bit

end RelativizedClasses
