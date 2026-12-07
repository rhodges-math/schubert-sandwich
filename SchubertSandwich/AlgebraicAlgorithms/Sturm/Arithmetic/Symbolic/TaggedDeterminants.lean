import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Symbolic.Packing
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.DenseExponentFrame
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Symbolic.Numerators
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.FactorRouting
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Symbolic.Capacity
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.DeterminantSize
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.LocalSigns

/-! # Exact determinant coefficient readout for the tagged Sturm matrix -/

namespace RelativizedClasses

open PolynomialSystems PolynomialSystems.SturmMatrixTag Matrix
open scoped Polynomial

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ
private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private theorem sturmRadixWord_zero {q vars : ℕ} (base : ℕ) :
    radixWordPolynomial (q := q) base (0 : Coeff vars) = 0 := by
  simp only [radixWordPolynomial, map_zero, Polynomial.map_zero]

private theorem sturmRadixWord_one {q vars : ℕ} (base : ℕ) :
    radixWordPolynomial (q := q) base (1 : Coeff vars) = 1 := by
  simp only [radixWordPolynomial, map_one, Polynomial.map_one]

/-- The tagged determinant uses the two contiguous input coefficient banks. -/
noncomputable def sturmDeterminantInputs {q vars : ℕ} (base count : ℕ)
    (t : SturmMatrixTag) (slot exponentCount width : ℕ) (p r : (Coeff vars)[X]) :
    Fin (sturmDeterminantSchedule q t slot count exponentCount width).literalCount → Bool :=
  fun wire => sturmCoefficientBits (q := q) base count p r wire.val

/-- Evaluating the determinant route loads exactly the radix-encoded tagged matrix into the
interpolation grid. -/
theorem sturmDeterminantRoute_pack {q vars : ℕ} (base count : ℕ)
    (t : SturmMatrixTag) (slot exponentCount width : ℕ) (ht : t.order ≤ 2 ^ q)
    (p r : (Coeff vars)[X]) (hp : p.natDegree < count) (hr : r.natDegree < count) :
    let A := t.matrix p r slot
    let input := sturmDeterminantInputs (q := q) base count t slot exponentCount width p r
    let source := bitSource ((2 * count) * (2 ^ q * 2 ^ q))
    (fun wire : Fin (polynomialDeterminantSchedule q t.order exponentCount width).literalCount =>
      (sturmDeterminantRoute q t slot count wire.val).eval (source.contents input source.depth)) =
      polynomialMatrixGridInputs (radixMatrixWord ht base A) := by
  intro A input source
  funext wire
  let G := integerPolynomialGrid q
  let N := 2 ^ q
  let W := N * N
  obtain ⟨cell, bit, hwire⟩ := exists_block_address (show Fin ((N * N) * G.width) from wire)
  obtain ⟨row, col, hcell⟩ := exists_block_address cell
  let operand (cell : Fin (N * N)) := polynomialPrefixBits
    (radixMatrixWord ht base A
      ⟨cell.val / N, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr cell.isLt⟩
      ⟨cell.val % N, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
  have hdiv : wire.val / G.width = cell.val := by rw [hwire, block_address_div cell bit]
  have hmod : wire.val % G.width = bit.val := by rw [hwire, block_address_mod cell bit]
  have hi : cell.val / N = row.val := by rw [hcell, block_address_div row col]
  have hj : cell.val % N = col.val := by rw [hcell, block_address_mod row col]
  change (sturmDeterminantRoute q t slot count wire.val).eval _ = G.packBlocks operand wire
  unfold sturmDeterminantRoute LayerSchedule.packBlocks
  change
    (if wire.val % G.width < W then
      if wire.val / G.width / N < t.order ∧ wire.val / G.width % N < t.order then
        sturmEntryGate t slot count W (wire.val / G.width / N) (wire.val / G.width % N)
          (wire.val % G.width)
      else .constant (decide (wire.val / G.width / N = wire.val / G.width % N ∧
        wire.val % G.width = 0))
    else .constant false).eval (source.contents input source.depth) = _
  simp only [hdiv, hmod, hi, hj]
  by_cases hbit : bit.val < W
  · let e : Fin W := ⟨bit.val, hbit⟩
    have hG : bit.val < G.literalCount := hbit
    rw [ite_eq_left hbit, dite_eq_left hG]
    change _ = operand cell e
    have hRead : ∀ k < (2 * count) * W,
        source.contents input source.depth k = sturmCoefficientBits (q := q) base count p r k := by
      intro k hk
      exact bitSource_contents input (⟨k, hk⟩ : Fin ((2 * count) * W))
    have hRow : (⟨cell.val / N,
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr cell.isLt⟩ : Fin N) = row := Fin.ext hi
    have hCol : (⟨cell.val % N, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin N) = col := Fin.ext hj
    unfold operand
    rw [hRow, hCol]
    by_cases hRow' : row.val < t.order
    · by_cases hCol' : col.val < t.order
      · rw [ite_eq_left (And.intro hRow' hCol')]
        rw [sturmEntryGate_congr t slot row.val col.val e _ _ hRead]
        rw [radixMatrixWord, Matrix.map_apply, PolynomialSystems.MatrixPadding.identityPad,
          dite_eq_left hRow', dite_eq_left hCol']
        exact sturmEntryGate_eval base count t slot row.val col.val p r hp hr e
      · have hnEq : row.val ≠ col.val := fun h => hCol' (h ▸ hRow')
        rw [ite_eq_right (fun h => hCol' h.2), AddressedGate.eval]
        rw [radixMatrixWord, Matrix.map_apply, PolynomialSystems.MatrixPadding.identityPad,
          dite_eq_left hRow', dite_eq_right hCol',
          sturmRadixWord_zero, polynomialPrefixBits_zero, decide_eq_false (fun h => hnEq h.1)]
    · have hNo : ¬ (row.val < t.order ∧ col.val < t.order) := fun h => hRow' h.1
      rw [ite_eq_right hNo, AddressedGate.eval]
      rw [radixMatrixWord, Matrix.map_apply, PolynomialSystems.MatrixPadding.identityPad,
        dite_eq_right hRow']
      by_cases hCol' : col.val < t.order
      · have hnEq : row.val ≠ col.val := fun h => hRow' (h.symm ▸ hCol')
        rw [ite_eq_left hCol', sturmRadixWord_zero, polynomialPrefixBits_zero,
          decide_eq_false (fun h => hnEq h.1)]
      · rw [ite_eq_right hCol']
        by_cases hEq : row = col
        · have hv := congrArg Fin.val hEq
          rw [ite_eq_left hEq, sturmRadixWord_one, polynomialPrefixBits_one]
          change decide (row.val = col.val ∧ bit.val = 0) = decide (bit.val = 0)
          simp [hv]
        · rw [ite_eq_right hEq, sturmRadixWord_zero, polynomialPrefixBits_zero,
            decide_eq_false (fun h => hEq (Fin.ext h.1))]
  · have hG : ¬ bit.val < G.literalCount := hbit
    rw [ite_eq_right hbit, dite_eq_right hG, AddressedGate.eval]

/-- Read any coefficient of the ordinary determinant or of a Cramer numerator. -/
theorem sturmDeterminantSchedule_coeff {q vars sampleBits : ℕ} (hq : 0 < q) (base count : ℕ)
    (t : SturmMatrixTag) (slot : ℕ) (ht : t.order + 1 ≤ 2 ^ q)
    (hb : 1 < base) (heCount : base ^ vars + 1 ≤ 2 ^ q)
    (p r : (Coeff vars)[X]) (hp : p.natDegree < count) (hr : r.natDegree < count)
    (hA : ∀ i j, (t.matrix p r slot i j).totalDegree < base)
    (hDet : (t.matrix p r slot).det.totalDegree < base)
    (hSample : ∀ i : Fin (base ^ vars), |(radixMatrixSample base (t.matrix p r slot) (i.val
      : ℤ)).det| ≤ 2 ^ sampleBits)
    (hw : fixedScaleDivisionCapacity (integerGridDeterminantWidth (base ^ vars) sampleBits + 1)
      (integerGridDeterminantWidth (base ^ vars) sampleBits) < 2 ^ q)
    (e : Fin vars →₀ ℕ) (he : ∀ i, e i < base) (bit : Fin (2 ^ q)) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let S := sturmDeterminantSchedule q t slot count ec width
    S.contents (sturmDeterminantInputs base count t slot ec width p r) S.depth
      (radixExponent base e * (parallelDivisionSchedule q width).width + bit.val) =
      modularBit ((t.matrix p r slot).det.coeff e : Word q) bit := by
  intro ec width S
  dsimp only [S, sturmDeterminantSchedule]
  rw [LayerSchedule.routeInto_contents,
    sturmDeterminantRoute_pack base count t slot ec width ((Nat.le_succ _).trans ht) p r hp hr]
  exact polynomialDeterminantSchedule_coeff hq ht base hb heCount (t.matrix p r slot)
    hA hDet hSample hw e he bit

end RelativizedClasses

/-! # A parallel family of tagged Sturm determinants with the operands retained -/

namespace RelativizedClasses

open Complexity PolynomialSystems Matrix
open scoped Polynomial


/-- A core block corresponds to one ordinary or replaced column determinant. -/
def sturmCramerCoreRoute (q : ℕ) (t : SturmMatrixTag)
    (count exponentCount width wire : ℕ) : AddressedGate :=
  let D := polynomialDeterminantSchedule q t.order exponentCount width
  let localWire := wire % D.width
  if localWire < D.literalCount then sturmDeterminantRoute q t (wire / D.width) count localWire
  else .constant false

/-- The Cramer family retains the two operands for subsequent shifted coefficient products. -/
abbrev sturmCramerBank (q : ℕ) (t : SturmMatrixTag) (count exponentCount width : ℕ)
    : LayerSchedule :=
  let inputWidth := (2 * count) * (2 ^ q * 2 ^ q)
  let D := (polynomialDeterminantSchedule q t.order exponentCount width).replicate (t.order + 1)
  (bitSource inputWidth).routeInto (D.carryAlong inputWidth)
    (D.carryRoute (sturmCramerCoreRoute q t count exponentCount width) AddressedGate.copy)

/-- The parallel bank of tagged Cramer determinants has a polynomial-time directory. -/
theorem sturmCramerBankDirectory {q count exponentCount width : List Bool → ℕ}
    {t : List Bool → SturmMatrixTag} (hq : UnaryFn q)
    (hQ : FPPred (fun x => (t x).quotient = true))
    (hm : DirectoryNat (fun x => (t x).leftDegree))
    (hn : DirectoryNat (fun x => (t x).rightDegree))
    (hj : DirectoryNat (fun x => (t x).candidate))
    (hc : DirectoryNat count) (he : DirectoryNat exponentCount) (hw : DirectoryNat width) :
    LayerDirectory (fun x => sturmCramerBank (q x) (t x) (count x) (exponentCount x)
      (width x)) := by
  let N := DirectoryNat.twoPow hq
  let W := ((DirectoryNat.constant 2).mul hc).mul (N.mul N)
  let order := sturmMatrixOrder_directory hQ hm hn hj
  let D := polynomialDeterminantDirectory hq order he hw
  apply (LayerDirectory.source W).routeCarryAlong (D.replicate (order.add (.constant 1))) W
  · intro shape layer wire hf _ hi
    let width := D.width.comp hf
    let k := hi.mod width
    exact .branch (k.lt (D.literalCount.comp hf))
      (sturmDeterminantRoute_directory (hq.comp hf) (hQ.comp hf) (hm.comp hf) (hn.comp hf)
        (hj.comp hf)
        (hi.div width) (hc.comp hf) k) (DirectoryGate.constant false)
  · intro shape layer wire hf _ hi
    exact .copy hi

private theorem sturmCramerCoreRoute_pack {q vars : ℕ} (base count : ℕ) (t : SturmMatrixTag)
    (exponentCount width : ℕ) (ht : t.order ≤ 2 ^ q)
    (p r : (Coeff vars)[X]) (hp : p.natDegree < count) (hr : r.natDegree < count) :
    let F := bitSource ((2 * count) * (2 ^ q * 2 ^ q))
    let input := sturmDeterminantInputs (q := q) base count t 0 exponentCount width p r
    let D := polynomialDeterminantSchedule q t.order exponentCount width
    (fun wire : Fin (D.replicate (t.order + 1)).literalCount =>
      (sturmCramerCoreRoute q t count exponentCount width wire.val).eval (F.contents input
        F.depth)) =
      D.packBlocks (fun i : Fin (t.order + 1) =>
        polynomialMatrixGridInputs (radixMatrixWord ht base (t.matrix p r i.val))) := by
  intro F input D
  funext wire
  obtain ⟨slot, bit, hwire⟩ := exists_block_address wire
  change (if wire.val % D.width < D.literalCount then
    sturmDeterminantRoute q t (wire.val / D.width) count (wire.val % D.width)
    else .constant false).eval (F.contents input F.depth) = _
  simp only [hwire, LayerSchedule.packBlocks, block_address_div slot bit, block_address_mod
    slot bit]
  by_cases h : bit.val < D.literalCount
  · rw [ite_eq_left h, dite_eq_left h]
    exact congrFun (sturmDeterminantRoute_pack base count t slot.val exponentCount width ht
      p r hp hr)
      (⟨bit.val, h⟩ : Fin D.literalCount)
  · rw [ite_eq_right h, dite_eq_right h, AddressedGate.eval]

/-- Every family block is one exact tagged determinant schedule. -/
theorem sturmCramerBank_block {q vars : ℕ} (base count : ℕ) (t : SturmMatrixTag)
    (exponentCount width : ℕ) (ht : t.order ≤ 2 ^ q)
    (p r : (Coeff vars)[X]) (hp : p.natDegree < count) (hr : r.natDegree < count)
    (slot : Fin (t.order + 1)) (bit : Fin (polynomialDeterminantSchedule q t.order exponentCount
      width).width) :
    let input := sturmDeterminantInputs (q := q) base count t 0 exponentCount width p r
    let D := polynomialDeterminantSchedule q t.order exponentCount width
    let S := sturmCramerBank q t count exponentCount width
    S.contents input S.depth (slot.val * D.width + bit.val) =
      D.contents (polynomialMatrixGridInputs (radixMatrixWord ht base (t.matrix p r slot.val)))
        D.depth bit.val := by
  intro input D S
  dsimp only [S, sturmCramerBank]
  rw [LayerSchedule.routeCarryAlong_contents,
    sturmCramerCoreRoute_pack base count t exponentCount width ht p r hp hr]
  rw [LayerSchedule.carryAlong_core _ _ _ (block_address_lt slot bit)]
  exact D.replicate_contents _ D.depth slot bit

/-- Input coefficients remain available after all determinant columns are computed. -/
theorem sturmCramerBank_retained {q vars : ℕ} (base count : ℕ) (t : SturmMatrixTag)
    (exponentCount width : ℕ) (p r : (Coeff vars)[X]) (i : Fin ((2 * count) * (2 ^ q * 2 ^ q))) :
    let input := sturmDeterminantInputs (q := q) base count t 0 exponentCount width p r
    let D := polynomialDeterminantSchedule q t.order exponentCount width
    let S := sturmCramerBank q t count exponentCount width
    S.contents input S.depth ((t.order + 1) * D.width + i.val) =
      sturmCoefficientBits (q := q) base count p r i.val := by
  intro input D S
  dsimp only [S, sturmCramerBank]
  rw [LayerSchedule.routeCarryAlong_contents]
  change ((D.replicate (t.order + 1)).carryAlong _).contents _ _
    ((D.replicate (t.order + 1)).width + i.val) = _
  rw [LayerSchedule.carryAlong_retained _ _ _ le_rfl i]
  exact bitSource_contents input i

/-- Each compact result word is the exact tagged determinant coefficient. -/
theorem sturmCramerBank_coeff {q vars sampleBits : ℕ} (hq : 0 < q) (base count : ℕ)
    (t : SturmMatrixTag) (ht : t.order + 1 ≤ 2 ^ q)
    (hb : 1 < base) (heCount : base ^ vars + 1 ≤ 2 ^ q)
    (p r : (Coeff vars)[X]) (hp : p.natDegree < count) (hr : r.natDegree < count)
    (slot : Fin (t.order + 1))
    (hA : ∀ i j, (t.matrix p r slot.val i j).totalDegree < base)
    (hDet : (t.matrix p r slot.val).det.totalDegree < base)
    (hSample : ∀ i : Fin (base ^ vars),
      |(radixMatrixSample base (t.matrix p r slot.val) (i.val : ℤ)).det| ≤ 2 ^ sampleBits)
    (hw : fixedScaleDivisionCapacity (integerGridDeterminantWidth (base ^ vars) sampleBits + 1)
      (integerGridDeterminantWidth (base ^ vars) sampleBits) < 2 ^ q)
    (e : Fin vars →₀ ℕ) (he : ∀ i, e i < base) (bit : Fin (2 ^ q)) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let D := polynomialDeterminantSchedule q t.order ec width
    let S := sturmCramerBank q t count ec width
    S.contents (sturmDeterminantInputs base count t 0 ec width p r) S.depth
        (slot.val * D.width + (radixExponent base e * (parallelDivisionSchedule q width).width
          + bit.val)) =
      modularBit ((t.matrix p r slot.val).det.coeff e : Word q) bit := by
  intro ec width D S
  let P := parallelDivisionSchedule q width
  let j : Fin P.width := bit.castLE P.resultCount_le
  let k : Fin ec := ⟨radixExponent base e, radixExponent_lt hb e he⟩
  have h : k.val * P.width + j.val < D.width := by
    apply (block_address_lt k j).trans_le
    change ec * P.width ≤ max _ (max _ (max _ (ec * P.width)))
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let i : Fin D.width := ⟨k.val * P.width + j.val, h⟩
  exact (sturmCramerBank_block base count t ec width ((Nat.le_succ _).trans ht) p r hp hr
    slot i).trans
    (polynomialDeterminantSchedule_coeff hq ht base hb heCount (t.matrix p r slot.val)
      hA hDet hSample hw e he bit)

end RelativizedClasses

/-! # A tagged determinant can be read as an entire radix polynomial prefix -/

namespace RelativizedClasses

open Complexity PolynomialSystems Matrix
open scoped Polynomial


/-- Degree and sample bounds on all reserved determinant columns. -/
structure SturmGridBounds {vars : ℕ} (base : ℕ) (t : SturmMatrixTag)
    (p r : (Coeff vars)[X]) (sampleBits : ℕ) : Prop where
  entry : ∀ (slot : Fin (t.order + 1)) i j, (t.matrix p r slot.val i j).totalDegree < base
  determinant : ∀ slot : Fin (t.order + 1), (t.matrix p r slot.val).det.totalDegree < base
  sample : ∀ (slot : Fin (t.order + 1)) (i : Fin (base ^ vars)),
    |(radixMatrixSample base (t.matrix p r slot.val) (i.val : ℤ)).det| ≤ 2 ^ sampleBits

/-- The divider blocks are compressed to a contiguous radix prefix. -/
def sturmCramerBitGate (q : ℕ) (t : SturmMatrixTag) (count width slot wire : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let D := polynomialDeterminantSchedule q t.order count width
  let P := parallelDivisionSchedule q width
  if wire / N < count then .copy (slot * D.width + (wire / N * P.width + wire % N))
  else .constant false

/-- The gate reading a bit of the selected Cramer determinant is polynomial-time addressable. -/
theorem sturmCramerBitGate_directory {q count width slot wire : List Bool → ℕ}
    {t : List Bool → SturmMatrixTag} (hq : UnaryFn q) (ht : DirectoryNat (fun x => (t x).order))
    (hc : DirectoryNat count) (hw : DirectoryNat width) (hs : DirectoryNat slot)
      (hi : DirectoryNat wire) :
    DirectoryGate (fun x => sturmCramerBitGate (q x) (t x) (count x) (width x) (slot x)
      (wire x)) := by
  let N := DirectoryNat.twoPow hq
  let D := (polynomialDeterminantDirectory hq ht hc hw).width
  let P := (parallelDivisionDirectory hq hw).width
  let e := hi.div N
  let b := hi.mod N
  exact .branch (e.lt hc) (.copy (((hs.mul D).add ((e.mul P).add b)))) (DirectoryGate.constant
    false)

/-- A complete determinant prefix, including zero padding beyond the radix box. -/
theorem sturmCramerBitGate_eval {q vars sampleBits : ℕ} (hq : 0 < q) (base count : ℕ)
    (t : SturmMatrixTag) (ht : t.order + 1 ≤ 2 ^ q)
    (hb : 1 < base) (heCount : base ^ vars + 1 ≤ 2 ^ q)
    (p r : (Coeff vars)[X]) (hp : p.natDegree < count) (hr : r.natDegree < count)
    (hGrid : SturmGridBounds base t p r sampleBits)
    (hw : fixedScaleDivisionCapacity (integerGridDeterminantWidth (base ^ vars) sampleBits + 1)
      (integerGridDeterminantWidth (base ^ vars) sampleBits) < 2 ^ q)
    (slot : Fin (t.order + 1)) (bit : Fin (2 ^ q * 2 ^ q)) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let S := sturmCramerBank q t count ec width
    (sturmCramerBitGate q t ec width slot.val bit.val).eval
      (S.contents (sturmDeterminantInputs base count t 0 ec width p r) S.depth) =
      polynomialPrefixBits (radixWordPolynomial base (t.matrix p r slot.val).det) bit := by
  intro ec width S
  obtain ⟨j, b, hbit⟩ := exists_block_address bit
  have heq : bit = polynomialPrefixAddress j b := Fin.ext hbit
  rw [heq, polynomialPrefixBits_at]
  simp only [sturmCramerBitGate, polynomialPrefixAddress, block_address_div j b,
    block_address_mod j b]
  by_cases hj : j.val < ec
  · rw [ite_eq_left hj, AddressedGate.eval]
    let i : Fin ec := ⟨j.val, hj⟩
    let e := exponentAtAddress (n := vars) base i.val
    have hE : radixExponent base e = j.val := radixExponent_exponentAtAddress hb i
    have hRead := sturmCramerBank_coeff hq base count t ht hb heCount p r hp hr slot
      (hGrid.entry slot) (hGrid.determinant slot) (hGrid.sample slot) hw e
      (exponentAtAddress_lt (by omega) _) b
    change _ = modularBit ((radixWordPolynomial base (t.matrix p r slot.val).det).coeff j.val) b
    rw [radixWordPolynomial, Polynomial.coeff_map, ← hE,
      coeff_radixPolynomial base hb _ (hGrid.determinant slot) e (exponentAtAddress_lt
        (by omega) _)]
    exact hRead
  · rw [ite_eq_right hj, AddressedGate.eval]
    have hD := natDegree_radixPolynomial_lt base hb _ (hGrid.determinant slot)
    have hD' : (radixWordPolynomial (q := q) base (t.matrix p r slot.val).det).natDegree < ec :=
      Polynomial.natDegree_map_le.trans_lt hD
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hD'.trans_le (Nat.le_of_not_gt hj))]
    simp only [modularBit, ZMod.val_zero, Nat.zero_testBit]

end RelativizedClasses
