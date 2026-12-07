import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.DerivRows.Layout
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Geometric.NumeratorFrames
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Product.CircuitCorrect

/-! # Exact packed derivatives of symbolic Sturm rows -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ
private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))
private abbrev PrefixWidth (q : ℕ) := 2 ^ q * 2 ^ q

private noncomputable def derivativeWordInputs {q vars : ℕ} (base : ℕ) (p : SymbolicSturmRow
    (Coeff vars))
    (block : ℕ) : Fin (2 * 2 ^ q) → Bool :=
  carryInputs (modularBit ((radixWordPolynomial base (p.numerator.coeff (block / 2 ^ q + 1))).coeff
    (block % 2 ^ q))) (modularBit ((block / 2 ^ q + 1 : ℕ) : Word q))

private theorem sturmDerivativeInputGate_pack {q count base vars : ℕ} {layout
    : SturmRowPrefixLayout}
    {read : ℕ → Bool} {p : SymbolicSturmRow (Coeff vars)}
    (hp : layout.Reads q base count read p) (hDegree : p.numerator.natDegree < count) :
    let P := productSchedule q
    (fun wire : Fin (sturmDerivativeRowBank q count).literalCount =>
      (sturmDerivativeInputGate q count layout wire.val).eval read) =
      P.packBlocks (fun k : Fin (count * 2 ^ q) => derivativeWordInputs base p k.val) := by
  intro P
  funext wire
  obtain ⟨k, i, hwire⟩ := exists_block_address (show Fin ((count * 2 ^ q) * P.width) from wire)
  change (if wire.val % P.width < 2 ^ q then
      layout.coefficientGate 0 count (wire.val / P.width / 2 ^ q + 1)
        (wire.val / P.width % 2 ^ q * 2 ^ q + wire.val % P.width)
    else if wire.val % P.width < 2 * 2 ^ q then
      AddressedGate.constant ((wire.val / P.width / 2 ^ q + 1).testBit (wire.val % P.width - 2 ^ q))
    else AddressedGate.constant false).eval read = _
  simp only [LayerSchedule.packBlocks, hwire, block_address_div k i, block_address_mod k i]
  change _ = dite (i.val < 2 * 2 ^ q) (fun h => derivativeWordInputs base p k.val ⟨i.val, h⟩)
    (fun _ => false)
  by_cases h : i.val < 2 ^ q
  · have hs : i.val < 2 * 2 ^ q := by omega
    rw [ite_eq_left h, dite_eq_left hs]
    let j : Fin (2 ^ q) := ⟨k.val % 2 ^ q, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    let b : Fin (2 ^ q) := ⟨i.val, h⟩
    exact (layout.coefficientGate_eval (by simpa only [Nat.zero_add] using hp) hDegree _
      (polynomialPrefixAddress j b)).trans ((polynomialPrefixBits_at _ j b).trans
        (by simp only [derivativeWordInputs, carryInputs, dite_eq_left h]; rfl))
  · rw [ite_eq_right h]
    by_cases hs : i.val < 2 * 2 ^ q
    · rw [ite_eq_left hs, dite_eq_left hs, AddressedGate.eval]
      simp only [derivativeWordInputs, carryInputs, dite_eq_right h, modularBit_natCast]
    · rw [ite_eq_right hs, dite_eq_right hs, AddressedGate.eval]

private theorem radixDerivativeCoefficient {q vars : ℕ} (base : ℕ) (p : SymbolicSturmRow
    (Coeff vars))
    (k j : ℕ) :
    (radixWordPolynomial base (p.derivative.numerator.coeff k) : (Word q)[X]).coeff j =
      (radixWordPolynomial base (p.numerator.coeff (k + 1)) : (Word q)[X]).coeff j *
        ((k + 1 : ℕ) : Word q) := by
  let H : Coeff vars →+* (Word q)[X] :=
    (Polynomial.mapRingHom (Int.castRingHom (Word q))).comp (radixPolynomial base)
  change (H (p.numerator.derivative.coeff k)).coeff j = (H (p.numerator.coeff (k + 1))).coeff j * _
  have hScalar : Polynomial.C ((k + 1 : ℕ) : Word q) = ((k + 1 : ℕ) : (Word q)[X]) :=
    map_natCast (Polynomial.C : Word q →+* (Word q)[X]) (k + 1)
  rw [Polynomial.coeff_derivative, map_mul, ← (Nat.cast_succ (R := Coeff vars) k), map_natCast H,
    ← hScalar, Polynomial.coeff_mul_C]

private theorem sturmDerivativeRowStage_numerator {source : LayerSchedule} {q count base vars : ℕ}
    {layout : SturmRowPrefixLayout} {p : SymbolicSturmRow (Coeff vars)}
    (input : Fin source.literalCount → Bool) (hp : layout.Reads q base count (source.contents input
      source.depth) p)
    (hd : p.numerator.natDegree < count) (k : Fin count) (j b : Fin (2 ^ q)) :
    let S := sturmDerivativeRowStage source q count layout
    S.contents input S.depth (k.val * PrefixWidth q + (polynomialPrefixAddress j b).val) =
      polynomialPrefixBits (radixWordPolynomial base (p.derivative.numerator.coeff k.val))
        (polynomialPrefixAddress j b) := by
  intro S
  let P := productSchedule q
  let B := sturmDerivativeRowBank q count
  let gate := sturmDerivativeInputGate q count layout
  let A := source.routeInto (B.carryAlong source.width) (B.carryRoute gate AddressedGate.copy)
  let out := sturmDerivativeOutputGate q count B.width layout
  let inner := polynomialPrefixAddress j b
  let slot : Fin (count + 1) := k.castLE (Nat.le_succ count)
  let wire : Fin (sturmPackedRowWidth q count) :=
    ⟨slot.val * PrefixWidth q + inner.val, block_address_lt slot inner⟩
  let block : Fin (count * 2 ^ q) := ⟨k.val * 2 ^ q + j.val, block_address_lt k j⟩
  let pos : Fin P.width := b.castLE P.resultCount_le
  let address := block.val * P.width + pos.val
  let loaded := fun i : Fin B.literalCount => (gate i.val).eval (source.contents input source.depth)
  let held := fun i : Fin source.width => source.contents input source.depth i.val
  have hgroup : wire.val = block.val * 2 ^ q + b.val := by
    change k.val * (2 ^ q * 2 ^ q) + (j.val * 2 ^ q + b.val) =
      (k.val * 2 ^ q + j.val) * 2 ^ q + b.val
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hread : (out wire.val).eval (A.contents input A.depth) = A.contents input A.depth
    address := by
    change (if wire.val / PrefixWidth q < count then
      AddressedGate.copy (wire.val / 2 ^ q * P.width + wire.val % 2 ^ q)
      else AddressedGate.copy (B.width + (layout.denominator + wire.val % PrefixWidth
        q))).eval _ = _
    rw [show wire.val / PrefixWidth q = slot.val from block_address_div slot inner,
      ite_eq_left (show slot.val < count from k.isLt),
      hgroup, block_address_div block b, block_address_mod block b]
    rfl
  calc
    _ = A.contents input A.depth address :=
      (sturmPackedOutput_read A (sturmPackedRowWidth q count) B.width source.width out input
        wire).trans hread
    _ = (B.carryAlong source.width).contents (B.carryInputs loaded held) B.depth address :=
      congrFun (LayerSchedule.routeCarryAlong_contents source B source.width gate AddressedGate.copy
        input) address
    _ = B.contents loaded B.depth address := B.carryAlong_core loaded held (block_address_lt
      block pos)
    _ = P.contents (derivativeWordInputs base p block.val) P.depth b.val := by
      rw [show loaded = P.packBlocks (fun i : Fin (count * 2 ^ q) => derivativeWordInputs
        base p i.val) from
        sturmDerivativeInputGate_pack hp hd]
      exact P.replicate_contents _ P.depth block pos
    _ = _ := by
      rw [← LayerSchedule.eval_eq_contents, derivativeWordInputs, polynomialPrefixBits_at]
      rw [show block.val / 2 ^ q = k.val from block_address_div k j,
        show block.val % 2 ^ q = j.val from block_address_mod k j, radixDerivativeCoefficient]
      exact productSchedule_eval _ _ b

/-- Each packed numerator prefix is differentiated and the common denominator is copied. -/
theorem sturmDerivativeRowStage_reads {source : LayerSchedule} {q count base vars : ℕ}
    {layout : SturmRowPrefixLayout} {p : SymbolicSturmRow (Coeff vars)}
    (input : Fin source.literalCount → Bool)
    (hp : layout.Reads q base count (source.contents input source.depth) p)
    (hd : p.numerator.natDegree < count) :
    let S := sturmDerivativeRowStage source q count layout
    (SturmRowPrefixLayout.packed q count 0).Reads q base count (S.contents input S.depth)
      p.derivative := by
  intro S
  constructor
  · intro k bit
    obtain ⟨j, b, hbit⟩ := exists_block_address bit
    have he : bit = polynomialPrefixAddress j b := Fin.ext hbit
    rw [he]
    simpa only [SturmRowPrefixLayout.packed, Nat.zero_add] using
      sturmDerivativeRowStage_numerator input hp hd k j b
  · intro bit
    let B := sturmDerivativeRowBank q count
    let gate := sturmDerivativeInputGate q count layout
    let A := source.routeInto (B.carryAlong source.width) (B.carryRoute gate AddressedGate.copy)
    let out := sturmDerivativeOutputGate q count B.width layout
    let k : Fin (count + 1) := ⟨count, Nat.lt_succ_self _⟩
    let wire : Fin (sturmPackedRowWidth q count) := ⟨count * PrefixWidth q + bit.val,
      block_address_lt k bit⟩
    simp only [SturmRowPrefixLayout.packed, Nat.zero_add]
    calc
      _ = (out wire.val).eval (A.contents input A.depth) :=
        sturmPackedOutput_read A (sturmPackedRowWidth q count) B.width source.width out input wire
      _ = A.contents input A.depth (B.width + (layout.denominator + bit.val)) := by
        simp only [out, sturmDerivativeOutputGate, wire, ← show k.val = count from rfl,
          block_address_div k bit,
          block_address_mod k bit, Nat.lt_irrefl, ite_false, AddressedGate.eval]
      _ = _ := (sturmCarryAll_retained source B gate input (layout.denominator + bit.val)).trans
        (hp.2 bit)

end RelativizedClasses
