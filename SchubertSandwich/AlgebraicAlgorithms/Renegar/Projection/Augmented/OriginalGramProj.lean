import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.OriginalGramColumn
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.SturmInputs

/-! # Compute and extract one padded Sylvester Gram coefficient -/

namespace RelativizedClasses

open Complexity PolynomialSystems MvPolynomial

private abbrev W (q : ℕ) := 2 ^ q * 2 ^ q

/-- The characteristic polynomial's selected column occupies one standard base prefix. -/
def originalGramProjection (S : LayerSchedule) (q vars base rowCount m n k width : ℕ) :
    LayerSchedule :=
  let row := SturmRowPrefixLayout.packed q rowCount 0
  let p := row.shifted (sturmPackedRowWidth q rowCount)
  let A := originalGramSchedule S q m n base (base ^ (vars + 1)) width p row
  A.routeInto (bitSource (W q))
    (originalGramColumnGate q base (base ^ vars) k (parallelDivisionSchedule q width).width)

/-- The projection circuit that reads a coefficient of the original Gram pencil has a
polynomial-time directory. -/
theorem originalGramProjection_directory {S : List Bool → LayerSchedule}
    (hS : LayerDirectory S) {q vars base rowCount m n k width : List Bool → ℕ}
    (hq : UnaryFn q) (hv : UnaryFn vars) (hb : DirectoryNat base)
    (hr : DirectoryNat rowCount) (hm : DirectoryNat m) (hn : DirectoryNat n)
    (hk : DirectoryNat k) (hw : DirectoryNat width) :
    LayerDirectory (fun x => originalGramProjection (S x) (q x) (vars x)
      (base x) (rowCount x) (m x) (n x) (k x) (width x)) := by
  let N := DirectoryNat.twoPow hq
  let B := N.mul N
  let size := (hr.add (.constant 1)).mul B
  let row := SturmRowPrefixLayout.Directory.packed hq hr (.constant 0)
  let A := originalGramSchedule_directory hS hq hm hn hb (hb.powUnary (hv.add (.const 1)))
    hw (row.shifted size) row
  let stride := (parallelDivisionDirectory hq hw).width
  apply A.routeInto (LayerDirectory.source B)
  intro shape layer wire hf _ hi
  exact originalGramColumnGate_directory (hq.comp hf) (hb.comp hf)
    ((hb.powUnary hv).comp hf) (hk.comp hf) (stride.comp hf) hi

/-- The extracted prefix is the exact original Gram projection. -/
theorem originalGramProjection_prefix {S : LayerSchedule}
    {q vars base rowCount m n sampleBits k : ℕ}
    {p g : Polynomial (MvPolynomial (Fin vars) ℤ)}
    (input : Fin S.literalCount → Bool)
    (hp : ((SturmRowPrefixLayout.packed q rowCount 0).shifted (sturmPackedRowWidth q
      rowCount)).Reads
      q base rowCount (S.contents input S.depth) (SymbolicSturmRow.ofPolynomial p))
    (hg : (SturmRowPrefixLayout.packed q rowCount 0).Reads q base rowCount (S.contents
      input S.depth)
      (SymbolicSturmRow.ofPolynomial g))
    (hm : m < rowCount) (hn : n < rowCount) (hq : 0 < q)
    (hFit : (m + n) * (m + n) ≤ 2 ^ q) (hSize : m + n + 1 ≤ 2 ^ q)
    (hBase : 1 < base) (hCount : base ^ (vars + 1) + 1 ≤ 2 ^ q) (hk : k < base)
    (bit : Fin (W q)) :
    let pencil := flattenedCharPencil ((p.sylvester g m n).transpose * p.sylvester g m n)
    let width := integerGridDeterminantWidth (base ^ (vars + 1)) sampleBits
    let T := originalGramProjection S q vars base rowCount m n k width
    (∀ i j, (pencil i j).totalDegree < base) →
    pencil.det.totalDegree < base →
    (∀ i : Fin (base ^ (vars + 1)), |(radixMatrixSample base pencil (i.val : ℤ)).det|
      ≤ 2 ^ sampleBits) →
    fixedScaleDivisionCapacity (width + 1) width < 2 ^ q →
    (sylvesterGramCoeff p g m n k).totalDegree < base →
    T.contents input T.depth bit.val =
      polynomialPrefixBits (radixWordPolynomial base (sylvesterGramCoeff p g m n k)) bit := by
  intro pencil width T hEntry hDet hSample hDivision hDegree
  let row := SturmRowPrefixLayout.packed q rowCount 0
  let A := originalGramSchedule S q m n base (base ^ (vars + 1)) width
    (row.shifted (sturmPackedRowWidth q rowCount)) row
  let route := originalGramColumnGate q base (base ^ vars) k (parallelDivisionSchedule q
    width).width
  have h := congrFun (LayerSchedule.routeInto_contents A (bitSource (W q)) route input) bit.val
  change T.contents input T.depth bit.val = _ at h
  rw [h, bitSource_contents]
  refine originalGramColumnGate_read hBase _ hDegree _ (fun e he i => ?_) bit
  exact originalGramSchedule_coeff input hp hg hm hn hq hFit hSize hBase hCount
    k hk e he i hEntry hDet hSample hDivision

end RelativizedClasses
