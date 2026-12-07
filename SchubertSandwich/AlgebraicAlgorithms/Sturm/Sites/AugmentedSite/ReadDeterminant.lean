import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedLayout
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.CoefficientPrefixRouting

/-! # Read the unchanged determinant of a packed symbolic Sylvester pair -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ
private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Feed the unchanged determinant slot with the packed numerator pair. -/
abbrev sturmSiteDeterminant (S : LayerSchedule) (q : ℕ) (tag : SturmMatrixTag)
    (count ec width : ℕ) (a b : SturmRowPrefixLayout) : LayerSchedule :=
  S.routeInto (sturmDeterminantSchedule q tag tag.order count ec width) (sturmRowPairGate q
    count a b)

/-- The determinant schedule for a quotient or remainder site has a polynomial-time directory on the
tagged row layouts. -/
theorem sturmSiteDeterminant_directory {S : List Bool → LayerSchedule} {q count ec width
    : List Bool → ℕ}
    {tag : List Bool → SturmMatrixTag} {a b : List Bool → SturmRowPrefixLayout}
    (hS : LayerDirectory S) (hq : UnaryFn q)
    (hQ : FPPred (fun x => (tag x).quotient = true))
    (hm : DirectoryNat (fun x => (tag x).leftDegree))
    (hn : DirectoryNat (fun x => (tag x).rightDegree))
    (hj : DirectoryNat (fun x => (tag x).candidate))
    (hc : DirectoryNat count) (he : DirectoryNat ec) (hw : DirectoryNat width)
    (ha : SturmRowPrefixLayout.Directory a) (hb : SturmRowPrefixLayout.Directory b) :
    LayerDirectory (fun x => sturmSiteDeterminant (S x) (q x) (tag x) (count x) (ec x) (width x)
      (a x) (b x)) := by
  let order := sturmMatrixOrder_directory hQ hm hn hj
  apply hS.routeInto (sturmDeterminantDirectory hq hQ hm hn hj order hc he hw)
  intro shape layer wire hf _ hi
  exact sturmRowPairGate_directory (hq.comp hf) (hc.comp hf) (ha.comp hf) (hb.comp hf) hi

/-- Reading the strided determinant gives the exact prefix, with zeros after the radix box. -/
theorem sturmSiteDeterminant_prefix {S : LayerSchedule} {q vars base count sampleBits : ℕ}
    {t : SturmMatrixTag} {a b : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)}
    (input : Fin S.literalCount → Bool)
    (ha : a.Reads q base count (S.contents input S.depth) p)
    (hb : b.Reads q base count (S.contents input S.depth) r)
    (h : SturmPrefixArithmeticBounds q base count sampleBits t p r)
    (bit : Fin (2 ^ q * 2 ^ q)) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let C := sturmSiteDeterminant S q t count ec width a b
    let D := (t.matrix p.numerator r.numerator t.order).det
    (coefficientPrefixRoute q ec (parallelDivisionSchedule q width).width bit.val).eval
      (C.contents input C.depth) = polynomialPrefixBits (radixWordPolynomial base D) bit := by
  intro ec width C D
  let T := sturmDeterminantSchedule q t t.order count ec width
  let route := sturmRowPairGate q count a b
  have hInput : (fun i : Fin T.literalCount => (route i.val).eval (S.contents input S.depth)) =
      sturmDeterminantInputs (q := q) base count t t.order ec width p.numerator r.numerator :=
    funext (sturmRowPairGate_eval ha hb h.left_degree h.right_degree)
  have hContents := S.routeInto_contents T route input
  rw [hInput] at hContents
  change C.contents input C.depth = _ at hContents
  rw [hContents]
  let slot := Fin.last t.order
  refine coefficientPrefixRoute_eval h.radix D (h.grid.determinant slot)
    (parallelDivisionSchedule q width).width _ ?_ bit
  intro e he j
  exact sturmDeterminantSchedule_coeff h.q_pos base count t t.order h.order h.radix h.exponents
    p.numerator r.numerator h.left_degree h.right_degree (h.grid.entry slot)
    (h.grid.determinant slot) (h.grid.sample slot) h.division e he j

end RelativizedClasses
