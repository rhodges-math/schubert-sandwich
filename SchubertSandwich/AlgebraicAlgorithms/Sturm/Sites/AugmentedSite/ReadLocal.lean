import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.ReadLocalRows
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.ReadLocalChoice
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Readout.SpecializedReadProjection

/-! # Exact physical reads of the local Sturm leading-coefficient test -/

namespace RelativizedClasses

open PolynomialSystems

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ

private theorem sturmSiteLocalSchedule_prefix_scaled {S : LayerSchedule} {q vars base count
    sampleBits m n u v w : ℕ}
    {a b : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)}
    (input : Fin S.literalCount → Bool)
    (ha : a.Reads q base count (S.contents input S.depth) p)
    (hb : b.Reads q base count (S.contents input S.depth) r)
    (hu : SturmPrefixArithmeticBounds q base count sampleBits ⟨false, m, n, u⟩ p r)
    (hv : SturmPrefixArithmeticBounds q base count sampleBits ⟨false, m, n, v⟩ p r)
    (hRem : SturmPrefixArithmeticBounds q base count sampleBits ⟨true, u, v, 0⟩
      (p.normalizedAt r m n u).neg (p.normalizedAt r m n v))
    (hc : count < 2 ^ q) (hThree : 3 ≤ 2 ^ q) (hw : w < count) (h : v ≤ u) (bit : Fin
      (2 ^ q * 2 ^ q)) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let C := sturmSiteLocalSchedule S q count ec width m n u v w a b
    C.contents input C.depth bit.val =
      polynomialPrefixBits (radixWordPolynomial base (sturmLocalDegreeTest p r m n u v w)) bit := by
  intro ec width C
  let rows := sturmSiteLocalRows S q count ec width m n u v a b
  have ⟨hL, hR⟩ := sturmSiteLocalRows_reads input ha hb hu hv hc
  refine (sturmSiteLocalSchedule_read_scaled S q count ec width m n u v w a b h input
    bit.val).trans ?_
  rw [sturmLocalDegreeTest]
  exact sturmSiteScaledRemainder_prefix (S := rows) (power := w) input hL hR hRem hThree h
    (by omega) bit

private theorem sturmSiteLocal_prefix_coefficient {S : LayerSchedule} {q vars base count sampleBits
    m n u v w : ℕ}
    {a b : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)}
    (input : Fin S.literalCount → Bool)
    (ha : a.Reads q base count (S.contents input S.depth) p)
    (hb : b.Reads q base count (S.contents input S.depth) r)
    (hu : SturmPrefixArithmeticBounds q base count sampleBits ⟨false, m, n, u⟩ p r)
    (hv : SturmPrefixArithmeticBounds q base count sampleBits ⟨false, m, n, v⟩ p r)
    (hc : count < 2 ^ q) (hw : w < count) (h : ¬ v ≤ u) (bit : Fin (2 ^ q * 2 ^ q)) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let C := sturmSiteLocalSchedule S q count ec width m n u v w a b
    C.contents input C.depth bit.val =
      polynomialPrefixBits (radixWordPolynomial base (sturmLocalDegreeTest p r m n u v w)) bit := by
  intro ec width C
  let rows := sturmSiteLocalRows S q count ec width m n u v a b
  have hL := (sturmSiteLocalRows_reads input ha hb hu hv hc).1
  refine (sturmSiteLocalSchedule_read_coefficient S q count ec width m n u v w a b h input
    bit.val).trans ?_
  have hFall : u < v := Nat.lt_of_not_ge h
  rw [sturmLocalDegreeTest, SymbolicSturmRow.remainder, ite_eq_left hFall]
  exact sturmSiteCoefficientSign_prefix (S := rows) (q := q) (base := base) (count := count)
    (layout := SturmRowPrefixLayout.packed q count 0) (p := (p.normalizedAt r m n u).neg)
    input hL ⟨w, hw⟩ bit

/-- The local-leading site reads the full polynomial test, including zero padding. -/
theorem sturmSiteLocalSchedule_prefix {S : LayerSchedule} {q vars base count sampleBits m n
    u v w : ℕ}
    {a b : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)}
    (input : Fin S.literalCount → Bool)
    (ha : a.Reads q base count (S.contents input S.depth) p)
    (hb : b.Reads q base count (S.contents input S.depth) r)
    (hu : SturmPrefixArithmeticBounds q base count sampleBits ⟨false, m, n, u⟩ p r)
    (hv : SturmPrefixArithmeticBounds q base count sampleBits ⟨false, m, n, v⟩ p r)
    (hRem : SturmPrefixArithmeticBounds q base count sampleBits ⟨true, u, v, 0⟩
      (p.normalizedAt r m n u).neg (p.normalizedAt r m n v))
    (hc : count < 2 ^ q) (hThree : 3 ≤ 2 ^ q) (hw : w < count) (bit : Fin (2 ^ q * 2 ^ q)) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let C := sturmSiteLocalSchedule S q count ec width m n u v w a b
    C.contents input C.depth bit.val =
      polynomialPrefixBits (radixWordPolynomial base (sturmLocalDegreeTest p r m n u v w)) bit := by
  by_cases h : v ≤ u
  · exact sturmSiteLocalSchedule_prefix_scaled input ha hb hu hv hRem hc hThree hw h bit
  · exact sturmSiteLocal_prefix_coefficient input ha hb hu hv hc hw h bit

end RelativizedClasses
