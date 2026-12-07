import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Symbolic.Arithmetic
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.TarskiSteps

/-! # Addressed radix prefixes of symbolic Sturm rows -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ
private abbrev PWidth (q : ℕ) := 2 ^ q * 2 ^ q

/-- The numerator coefficients lie at equally spaced addresses. The shared
denominator may occupy a separate register. -/
structure SturmRowPrefixLayout where
  /-- The base address of the numerator coefficient prefixes. -/
  numerator : ℕ
  /-- The distance between consecutive coefficient prefix addresses. -/
  stride : ℕ
  /-- The address of the shared denominator prefix. -/
  denominator : ℕ

namespace SturmRowPrefixLayout

/-- A contiguous row stores the shared denominator after its numerator coefficients. -/
def packed (q count offset : ℕ) : SturmRowPrefixLayout :=
  ⟨offset, PWidth q, offset + count * PWidth q⟩

/-- Each addressed field holds its full radix coefficient prefix. -/
def Reads {vars : ℕ} (layout : SturmRowPrefixLayout) (q base count : ℕ)
    (read : ℕ → Bool) (row : SymbolicSturmRow (Coeff vars)) : Prop :=
  (∀ (k : Fin count) (bit : Fin (PWidth q)),
    read (layout.numerator + k.val * layout.stride + bit.val) =
      polynomialPrefixBits (radixWordPolynomial base (row.numerator.coeff k.val)) bit) ∧
  (∀ bit : Fin (PWidth q), read (layout.denominator + bit.val) =
    polynomialPrefixBits (radixWordPolynomial base row.denominator) bit)

/-- Compact binary descriptions of the three row addresses. -/
structure Directory (layout : List Bool → SturmRowPrefixLayout) : Prop where
  numerator : DirectoryNat (fun x => (layout x).numerator)
  stride : DirectoryNat (fun x => (layout x).stride)
  denominator : DirectoryNat (fun x => (layout x).denominator)

/-- A packed row layout has a polynomial-time directory from its word exponent, coefficient count
and offset. -/
theorem Directory.packed {q count offset : List Bool → ℕ} (hq : UnaryFn q)
    (hc : DirectoryNat count) (ho : DirectoryNat offset) :
    Directory (fun x => packed (q x) (count x) (offset x)) := by
  let N := DirectoryNat.twoPow hq
  exact ⟨ho, N.mul N, ho.add (hc.mul (N.mul N))⟩

/-- A polynomial-time re-encoding of the shape preserves the row layout directory. -/
theorem Directory.comp {layout : List Bool → SturmRowPrefixLayout} (h : Directory layout)
    {f : List Bool → List Bool} (hf : f ∈ Complexity.FP) :
    Directory (fun x => layout (f x)) :=
  ⟨h.numerator.comp hf, h.stride.comp hf, h.denominator.comp hf⟩

/-- Copy a numerator prefix or write its implicit zero padding. -/
def coefficientGate (layout : SturmRowPrefixLayout) (offset count k bit : ℕ) : AddressedGate :=
  if k < count then .copy (offset + (layout.numerator + k * layout.stride + bit)) else
    .constant false

/-- The gate that addresses a coefficient bit has a polynomial-time directory on compact row
fields. -/
theorem coefficientGate_directory {layout : List Bool → SturmRowPrefixLayout}
    {offset count k bit : List Bool → ℕ} (hl : Directory layout)
    (ho : DirectoryNat offset) (hc : DirectoryNat count) (hk : DirectoryNat k)
      (hb : DirectoryNat bit) :
    DirectoryGate (fun x => (layout x).coefficientGate (offset x) (count x) (k x) (bit x)) :=
  .branch (hk.lt hc) (.copy (ho.add ((hl.numerator.add (hk.mul hl.stride)).add hb)))
    (.constant false)

/-- The coefficient gate returns the exact radix-encoded numerator bit when the polynomial degree
fits the row. -/
theorem coefficientGate_eval {vars q base count offset : ℕ} {layout : SturmRowPrefixLayout}
    {read : ℕ → Bool} {row : SymbolicSturmRow (Coeff vars)}
    (hr : layout.Reads q base count (fun i => read (offset + i)) row)
    (hd : row.numerator.natDegree < count) (k : ℕ) (bit : Fin (PWidth q)) :
    (layout.coefficientGate offset count k bit.val).eval read =
      polynomialPrefixBits (radixWordPolynomial base (row.numerator.coeff k)) bit := by
  unfold coefficientGate
  by_cases h : k < count
  · rw [ite_eq_left h, AddressedGate.eval]
    exact hr.1 ⟨k, h⟩ bit
  · rw [ite_eq_right h, AddressedGate.eval,
      coeff_eq_zero_of_natDegree_lt (hd.trans_le (Nat.le_of_not_gt h)), sturmPrefix_zero]

end SturmRowPrefixLayout

/-- The arithmetic bank takes the left and right numerator prefixes consecutively. -/
def sturmRowPairGate (q count : ℕ) (a b : SturmRowPrefixLayout) (wire : ℕ) : AddressedGate :=
  let k := wire / PWidth q
  let bit := wire % PWidth q
  if k < count then a.coefficientGate 0 count k bit else b.coefficientGate 0 count (k - count) bit

/-- The gate loading a pair of packed row numerators is polynomial-time addressable. -/
theorem sturmRowPairGate_directory {q count wire : List Bool → ℕ} {a b : List Bool →
    SturmRowPrefixLayout}
    (hq : UnaryFn q) (hc : DirectoryNat count)
    (ha : SturmRowPrefixLayout.Directory a) (hb : SturmRowPrefixLayout.Directory b)
    (hi : DirectoryNat wire) : DirectoryGate (fun x => sturmRowPairGate (q x) (count x) (a x)
      (b x) (wire x)) := by
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  let k := hi.div W
  let bit := hi.mod W
  exact .branch (k.lt hc)
    (SturmRowPrefixLayout.coefficientGate_directory ha (.constant 0) hc k bit)
    (SturmRowPrefixLayout.coefficientGate_directory hb (.constant 0) hc (k.sub hc) bit)

/-- With both rows in range, the loading gate supplies the two packed numerator prefixes. -/
theorem sturmRowPairGate_eval {vars q base count : ℕ}
    {a b : SturmRowPrefixLayout} {read : ℕ → Bool} {p r : SymbolicSturmRow (Coeff vars)}
    (ha : a.Reads q base count read p) (hb : b.Reads q base count read r)
    (hp : p.numerator.natDegree < count) (hr : r.numerator.natDegree < count)
    (wire : Fin ((2 * count) * PWidth q)) :
    (sturmRowPairGate q count a b wire.val).eval read =
      sturmCoefficientBits (q := q) base count p.numerator r.numerator wire.val := by
  obtain ⟨k, bit, he⟩ := exists_block_address wire
  rw [he, sturmCoefficientBits_block]
  simp only [sturmRowPairGate, block_address_div k bit, block_address_mod k bit]
  by_cases h : k.val < count
  · rw [ite_eq_left h, ite_eq_left h]
    exact SturmRowPrefixLayout.coefficientGate_eval (by simpa only [Nat.zero_add] using ha) hp _ bit
  · rw [ite_eq_right h, ite_eq_right h]
    exact SturmRowPrefixLayout.coefficientGate_eval (by simpa only [Nat.zero_add] using hb) hr _ bit

/-- The retained result of a routed core may be read at any natural address. -/
theorem sturmCarryAll_retained (source target : LayerSchedule) (route : ℕ → AddressedGate)
    (input : Fin source.literalCount → Bool) (k : ℕ) :
    let S := source.routeInto (target.carryAlong source.width) (target.carryRoute route
      AddressedGate.copy)
    S.contents input S.depth (target.width + k) = source.contents input source.depth k := by
  intro S
  dsimp only [S]
  rw [LayerSchedule.routeCarryAlong_contents]
  by_cases hk : k < source.width
  · exact target.carryAlong_retained _ _ le_rfl (⟨k, hk⟩ : Fin source.width)
  · have hn : ¬ target.width + k < (target.carryAlong source.width).width := by
      change ¬ target.width + k < target.width + source.width
      omega
    exact (contents_zero_outside (target.carryAlong source.width) _ _ _ hn).trans
      (contents_zero_outside source input _ k hk).symm

/-- Run the tagged arithmetic at two addressed rows while keeping all source registers. -/
abbrev sturmPrefixedRowArithmetic (source : LayerSchedule) (q : ℕ) (tag : SturmMatrixTag)
    (count ec width : ℕ) (a b : SturmRowPrefixLayout) : LayerSchedule :=
  let T := sturmRowArithmetic q tag count ec width
  source.routeInto (T.carryAlong source.width) (T.carryRoute (sturmRowPairGate q count a b)
    AddressedGate.copy)

/-- Tagged row arithmetic has a polynomial-time directory when both packed input layouts do. -/
theorem sturmPrefixedRowArithmeticDirectory {source : List Bool → LayerSchedule}
    {q count ec width : List Bool → ℕ} {tag : List Bool → SturmMatrixTag}
    {a b : List Bool → SturmRowPrefixLayout}
    (hs : LayerDirectory source) (hq : UnaryFn q)
    (hQ : FPPred (fun x => (tag x).quotient = true))
    (hm : DirectoryNat (fun x => (tag x).leftDegree))
    (hn : DirectoryNat (fun x => (tag x).rightDegree))
    (hj : DirectoryNat (fun x => (tag x).candidate))
    (hc : DirectoryNat count) (he : DirectoryNat ec) (hw : DirectoryNat width)
    (ha : SturmRowPrefixLayout.Directory a) (hb : SturmRowPrefixLayout.Directory b) :
    LayerDirectory (fun x => sturmPrefixedRowArithmetic (source x) (q x) (tag x) (count x)
      (ec x) (width x)
      (a x) (b x)) := by
  apply hs.routeCarryAlong (sturmRowArithmeticDirectory hq hQ hm hn hj hc he hw) hs.width
  · intro shape layer wire hf _ hi
    exact sturmRowPairGate_directory (hq.comp hf) (hc.comp hf) (ha.comp hf) (hb.comp hf) hi
  · intro shape layer wire hf _ hi
    exact .copy hi

/-- The interpolation and exact-division conditions of one tagged arithmetic bank. -/
structure SturmPrefixArithmeticBounds {vars : ℕ} (q base count sampleBits : ℕ)
    (t : SturmMatrixTag) (a b : SymbolicSturmRow (Coeff vars)) : Prop where
  q_pos : 0 < q
  order : t.order + 1 ≤ 2 ^ q
  radix : 1 < base
  exponents : base ^ vars + 1 ≤ 2 ^ q
  left_degree : a.numerator.natDegree < count
  right_degree : b.numerator.natDegree < count
  grid : SturmGridBounds base t a.numerator b.numerator sampleBits
  division : fixedScaleDivisionCapacity (integerGridDeterminantWidth (base ^ vars) sampleBits + 1)
    (integerGridDeterminantWidth (base ^ vars) sampleBits) < 2 ^ q

/-- A tagged row-arithmetic register reads the exact radix-encoded bit of the corresponding row
value. -/
theorem sturmPrefixedRowArithmetic_prefix {source : LayerSchedule} {q vars base count
    sampleBits : ℕ}
    {t : SturmMatrixTag} {a b : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)}
    (input : Fin source.literalCount → Bool)
    (ha : a.Reads q base count (source.contents input source.depth) p)
    (hb : b.Reads q base count (source.contents input source.depth) r)
    (h : SturmPrefixArithmeticBounds q base count sampleBits t p r)
    (k : Fin (2 ^ q)) (bit : Fin (PWidth q)) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let S := sturmPrefixedRowArithmetic source q t count ec width a b
    S.contents input S.depth (k.val * (densePolynomialSumBank q q).width + bit.val) =
      polynomialPrefixBits (radixWordPolynomial base (t.rowValue p.numerator r.numerator
        (2 ^ q) k.val)) bit := by
  intro ec width S
  let T := sturmRowArithmetic q t count ec width
  have hbit : bit.val < (densePolynomialSumBank q q).width :=
    bit.isLt.trans_le ((densePolynomialLinearOp q false).resultCount_le.trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos q)))
  have haddr : k.val * (densePolynomialSumBank q q).width + bit.val < T.width := by
    have hk := block_address_lt k (⟨bit.val, hbit⟩ : Fin (densePolynomialSumBank q q).width)
    exact hk.trans_le T.resultCount_le
  let x : Fin T.literalCount → Bool := fun i => (sturmRowPairGate q count a b i.val).eval
    (source.contents input source.depth)
  let y : Fin source.width → Bool := fun i => source.contents input source.depth i.val
  let addr := k.val * (densePolynomialSumBank q q).width + bit.val
  have hinput : x = sturmDeterminantInputs (q := q) base count t 0 ec width p.numerator
    r.numerator :=
    funext (sturmRowPairGate_eval ha hb h.left_degree h.right_degree)
  calc
    _ = (T.carryAlong source.width).contents (T.carryInputs x y) T.depth addr :=
      congrFun (LayerSchedule.routeCarryAlong_contents source T source.width
        (sturmRowPairGate q count a b) AddressedGate.copy input) addr
    _ = T.contents x T.depth addr := T.carryAlong_core x y haddr
    _ = _ := by
      rw [hinput]
      exact sturmRowArithmetic_prefix h.q_pos base count t h.order h.radix h.exponents p.numerator
        r.numerator
        h.left_degree h.right_degree h.grid h.division k bit

end RelativizedClasses
