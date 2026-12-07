import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.ReadDeterminant
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.Gcd

/-! # Physical common-factor and pivot projection words -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ

/-- Common-factor scans require the strict lower-degree and nonzero-side checks. -/
def sturmSitePivotActive (m n j : ℕ) (common secondZero : Bool) : Bool :=
  if common then !secondZero && decide (j < m ∧ j ≤ n) else decide (j ≤ n)

/-- The choice of whether a pivot determinant is active is a polynomial-time test on the degree tags
and zero flags. -/
theorem sturmSitePivotActive_directory {m n j : List Bool → ℕ} {common secondZero : List
    Bool → Bool}
    (hm : DirectoryNat m) (hn : DirectoryNat n) (hj : DirectoryNat j)
    (hC : FPPred (fun x => common x = true)) (hZ : FPPred (fun x => secondZero x = true)) :
    FPPred (fun x => sturmSitePivotActive (m x) (n x) (j x) (common x) (secondZero x) = true) := by
  let k := hj.le hn
  exact (k.and (hC.not.or ((hj.lt hm).and hZ.not))).of_iff (fun x => by
    cases common x <;> cases secondZero x <;> simp [sturmSitePivotActive, and_comm])

/-- The tagged top degree is the constant one, and an inactive candidate is zero. -/
def sturmSitePivotGate (q ec width m n j : ℕ) (common secondZero : Bool) (wire : ℕ) :
    AddressedGate :=
  if j = m then .constant (decide (wire = 0))
  else if sturmSitePivotActive m n j common secondZero then
    coefficientPrefixRoute q ec (parallelDivisionSchedule q width).width wire
  else .constant false

/-- The gate that reads an active pivot test or returns its padding value is computable in
polynomial time. -/
theorem sturmSitePivotGate_directory {q ec width m n j wire : List Bool → ℕ}
    {common secondZero : List Bool → Bool} (hq : UnaryFn q)
    (he : DirectoryNat ec) (hw : DirectoryNat width) (hm : DirectoryNat m)
    (hn : DirectoryNat n) (hj : DirectoryNat j) (hi : DirectoryNat wire)
    (hC : FPPred (fun x => common x = true)) (hZ : FPPred (fun x => secondZero x = true)) :
    DirectoryGate (fun x => sturmSitePivotGate (q x) (ec x) (width x) (m x) (n x) (j x)
      (common x) (secondZero x) (wire x)) :=
  .branch (hj.eq hm) (.test (hi.eq (.constant 0)))
    (.branch (sturmSitePivotActive_directory hm hn hj hC hZ)
      (coefficientPrefixRoute_directory hq he (parallelDivisionDirectory hq hw).width hi)
      (.constant false))

/-- Produce a single compact coefficient prefix for a Sylvester flag. -/
abbrev sturmSitePivotSchedule (S : LayerSchedule) (q count ec width m n j : ℕ)
    (common secondZero : Bool) (a b : SturmRowPrefixLayout) : LayerSchedule :=
  (sturmSiteDeterminant S q ⟨false, m, n, j⟩ count ec width a b).routeInto
    (bitSource (2 ^ q * 2 ^ q)) (sturmSitePivotGate q ec width m n j common secondZero)

/-- The schedule that evaluates the selected pivot test has a polynomial-time directory. -/
theorem sturmSitePivotSchedule_directory {S : List Bool → LayerSchedule}
    {q count ec width m n j : List Bool → ℕ} {common secondZero : List Bool → Bool}
    {a b : List Bool → SturmRowPrefixLayout} (hS : LayerDirectory S) (hq : UnaryFn q)
    (hc : DirectoryNat count) (he : DirectoryNat ec) (hw : DirectoryNat width)
    (hm : DirectoryNat m) (hn : DirectoryNat n) (hj : DirectoryNat j)
    (hC : FPPred (fun x => common x = true)) (hZ : FPPred (fun x => secondZero x = true))
    (ha : SturmRowPrefixLayout.Directory a) (hb : SturmRowPrefixLayout.Directory b) :
    LayerDirectory (fun x => sturmSitePivotSchedule (S x) (q x) (count x) (ec x) (width x)
      (m x) (n x) (j x) (common x) (secondZero x) (a x) (b x)) := by
  let N := DirectoryNat.twoPow hq
  let core := sturmSiteDeterminant_directory hS hq
    (tag := fun x => ⟨false, m x, n x, j x⟩) (FPPred.const (false = true)) hm hn hj hc he hw ha hb
  apply core.routeInto (LayerDirectory.source (N.mul N))
  intro shape layer wire hf _ hi
  exact sturmSitePivotGate_directory (hq.comp hf) (he.comp hf) (hw.comp hf) (hm.comp hf)
    (hn.comp hf)
    (hj.comp hf) hi (hC.comp hf) (hZ.comp hf)

/-- The two common-factor sites and the pivot site share the exact determinant readout. -/
theorem sturmSitePivotSchedule_prefix {S : LayerSchedule} {q vars base count sampleBits m n j : ℕ}
    {a b : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)}
    (common secondZero : Bool) (input : Fin S.literalCount → Bool)
    (ha : a.Reads q base count (S.contents input S.depth) p)
    (hb : b.Reads q base count (S.contents input S.depth) r)
    (h : SturmPrefixArithmeticBounds q base count sampleBits ⟨false, m, n, j⟩ p r)
    (bit : Fin (2 ^ q * 2 ^ q)) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let C := sturmSitePivotSchedule S q count ec width m n j common secondZero a b
    C.contents input C.depth bit.val =
      polynomialPrefixBits (radixWordPolynomial base
        (if common then p.commonFactorTest r m n j secondZero else p.pivotTest r m n j)) bit := by
  intro ec width C
  let tag : SturmMatrixTag := ⟨false, m, n, j⟩
  let T := sturmSiteDeterminant S q tag count ec width a b
  let route := sturmSitePivotGate q ec width m n j common secondZero
  have hDet : (tag.matrix p.numerator r.numerator tag.order).det =
      (p.cramerRow r m n j).denominator :=
    congrArg Matrix.det (SturmMatrixTag.matrix_sylvester p.numerator r.numerator m n j)
  have hRaw := sturmSiteDeterminant_prefix input ha hb h bit
  dsimp only at hRaw
  rw [hDet] at hRaw
  have hPoly :
      (if common then p.commonFactorTest r m n j secondZero else p.pivotTest r m n j) =
        if j = m then 1 else if sturmSitePivotActive m n j common secondZero then
          (p.cramerRow r m n j).denominator else 0 := by
    cases common <;> simp [SymbolicSturmRow.commonFactorTest, SymbolicSturmRow.pivotTest,
      sturmSitePivotActive]
  change (T.routeInto (bitSource _) route).contents input _ bit.val = _
  rw [LayerSchedule.routeInto_contents, bitSource_contents, hPoly]
  change (sturmSitePivotGate q ec width m n j common secondZero bit.val).eval (T.contents
    input T.depth) = _
  unfold sturmSitePivotGate
  by_cases ht : j = m
  · rw [ite_eq_left ht, ite_eq_left ht, AddressedGate.eval, sturmPrefix_one]
  · rw [ite_eq_right ht, ite_eq_right ht]
    by_cases ha' : sturmSitePivotActive m n j common secondZero = true
    · rw [ite_eq_left ha', ite_eq_left ha']
      exact hRaw
    · rw [ite_eq_right ha', ite_eq_right ha', AddressedGate.eval, sturmPrefix_zero]

end RelativizedClasses
