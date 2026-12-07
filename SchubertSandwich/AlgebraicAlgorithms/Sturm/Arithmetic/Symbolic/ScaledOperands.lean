import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Symbolic.Arithmetic

/-! # Retain the input coefficients and left denominator beside a triangular row -/

namespace RelativizedClasses

open Complexity PolynomialSystems
open scoped Polynomial

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ

/-- The saved segment holds both input polynomials and their left denominator. -/
abbrev sturmScaledInputWidth (q count : ℕ) : ℕ := (2 * count + 1) * (2 ^ q * 2 ^ q)

/-- Pack two coefficient prefixes and a left scale, using false after their allocated blocks. -/
noncomputable def sturmScaledInputBits {q vars : ℕ} (base count : ℕ)
    (p r : (Coeff vars)[X]) (leftScale : Coeff vars) (wire : ℕ) : Bool :=
  let W := 2 ^ q * 2 ^ q
  let S := 2 * count * W
  if wire < S then sturmCoefficientBits (q := q) base count p r wire
  else if h : wire - S < W then polynomialPrefixBits (radixWordPolynomial base leftScale)
    ⟨wire - S, h⟩
  else false

/-- One retained frame reuses all data needed for the final coefficient products. -/
abbrev sturmScaledArithmeticFrame (q : ℕ) (t : SturmMatrixTag) (count ec width : ℕ)
    : LayerSchedule :=
  let A := sturmRowArithmetic q t count ec width
  let W := sturmScaledInputWidth q count
  (bitSource W).routeInto (A.carryAlong W) (A.carryRoute .copy .copy)

/-- The scaled arithmetic input stage has a polynomial-time directory on the tagged determinant and
packing parameters. -/
theorem sturmScaledInputDirectory {q count ec width : List Bool → ℕ}
    {t : List Bool → SturmMatrixTag} (hq : UnaryFn q)
    (hQ : FPPred (fun x => (t x).quotient = true))
    (hm : DirectoryNat (fun x => (t x).leftDegree))
    (hn : DirectoryNat (fun x => (t x).rightDegree))
    (hj : DirectoryNat (fun x => (t x).candidate))
    (hc : DirectoryNat count) (he : DirectoryNat ec) (hw : DirectoryNat width) :
    LayerDirectory (fun x => sturmScaledArithmeticFrame (q x) (t x) (count x) (ec x)
      (width x)) := by
  let N := DirectoryNat.twoPow hq
  let W := (((DirectoryNat.constant 2).mul hc).add (.constant 1)).mul (N.mul N)
  apply (LayerDirectory.source W).routeCarryAlong (sturmRowArithmeticDirectory hq hQ hm hn
    hj hc he hw) W
  · intro shape layer wire _ _ hi
    exact .copy hi
  · intro shape layer wire _ _ hi
    exact .copy hi

/-- The literal assignments of the scaled input stage are the bits of its two packed polynomials and
left scale. -/
noncomputable def sturmScaledInputs {q vars : ℕ} (base count : ℕ) (t : SturmMatrixTag)
    (ec width : ℕ) (p r : (Coeff vars)[X]) (leftScale : Coeff vars) :
    Fin (sturmScaledArithmeticFrame q t count ec width).literalCount → Bool :=
  fun wire => sturmScaledInputBits (q := q) base count p r leftScale wire.val

private theorem sturmScaledArithmeticFrame_agrees {q vars : ℕ} (base count : ℕ) (t : SturmMatrixTag)
    (ec width : ℕ) (p r : (Coeff vars)[X]) (leftScale : Coeff vars) :
    let F := bitSource (sturmScaledInputWidth q count)
    let A := sturmRowArithmetic q t count ec width
    let input := sturmScaledInputs (q := q) base count t ec width p r leftScale
    (fun i : Fin A.literalCount => (AddressedGate.copy i.val).eval (F.contents input F.depth)) =
      sturmDeterminantInputs base count t 0 ec width p r := by
  intro F A input
  funext i
  have hi : i.val < 2 * count * (2 ^ q * 2 ^ q) := i.isLt
  have hF : i.val < F.literalCount := by
    apply hi.trans_le
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  change F.contents input F.depth i.val = _
  rw [bitSource_contents (width := sturmScaledInputWidth q count) input ⟨i.val, hF⟩]
  simp only [input, sturmScaledInputs, sturmScaledInputBits, sturmDeterminantInputs, ite_eq_left hi]

/-- The retained frame reproduces the ordinary numerator and denominator bank. -/
theorem sturmScaledInput_core {q vars : ℕ} (base count : ℕ) (t : SturmMatrixTag)
    (ec width : ℕ) (p r : (Coeff vars)[X]) (leftScale : Coeff vars)
    (bit : Fin (sturmRowArithmetic q t count ec width).width) :
    let A := sturmRowArithmetic q t count ec width
    let S := sturmScaledArithmeticFrame q t count ec width
    S.contents (sturmScaledInputs base count t ec width p r leftScale) S.depth bit.val =
      A.contents (sturmDeterminantInputs base count t 0 ec width p r) A.depth bit.val := by
  intro A S
  let W := sturmScaledInputWidth q count
  let F := bitSource W
  let input := sturmScaledInputs (q := q) base count t ec width p r leftScale
  have h := LayerSchedule.routeCarryAlong_contents F A W .copy .copy input
  change S.contents input S.depth = _ at h
  change S.contents input S.depth bit.val = _
  rw [h, sturmScaledArithmeticFrame_agrees base count t ec width p r leftScale]
  exact LayerSchedule.carryAlong_core _ _ _ bit.isLt

/-- The scaled input stage preserves the packed operand and scale bits in its saved registers. -/
theorem sturmScaledInput_saved {q vars : ℕ} (base count : ℕ) (t : SturmMatrixTag)
    (ec width : ℕ) (p r : (Coeff vars)[X]) (leftScale : Coeff vars)
    (bit : Fin (sturmScaledInputWidth q count)) :
    let A := sturmRowArithmetic q t count ec width
    let S := sturmScaledArithmeticFrame q t count ec width
    S.contents (sturmScaledInputs base count t ec width p r leftScale) S.depth (A.width + bit.val) =
      sturmScaledInputBits (q := q) base count p r leftScale bit.val := by
  intro A S
  let W := sturmScaledInputWidth q count
  let F := bitSource W
  let input := sturmScaledInputs (q := q) base count t ec width p r leftScale
  have h := LayerSchedule.routeCarryAlong_contents F A W .copy .copy input
  change S.contents input S.depth = _ at h
  change S.contents input S.depth (A.width + bit.val) = _
  rw [h, LayerSchedule.carryAlong_retained _ _ _ le_rfl bit]
  exact bitSource_contents _ bit

end RelativizedClasses

/-! # Coefficient reads from the computed triangular rows and saved inputs -/

namespace RelativizedClasses

open Complexity PolynomialSystems
open scoped Polynomial


/-- A computed quotient coefficient or denominator lives at the start of its row block. -/
def sturmComputedRowGate (q output bit : ℕ) : AddressedGate :=
  .copy (output * (densePolynomialSumBank q q).width + bit)

/-- The gate reading a coefficient bit from a computed row slot is polynomial-time addressable. -/
theorem sturmComputedRowGate_directory {q output bit : List Bool → ℕ} (hq : UnaryFn q)
    (ho : DirectoryNat output) (hb : DirectoryNat bit) :
    DirectoryGate (fun x => sturmComputedRowGate (q x) (output x) (bit x)) :=
  .copy ((ho.mul (densePolynomialSumBankDirectory hq hq).width).add hb)

/-- The held coefficient blocks are contiguous after the computed result. -/
def sturmSavedBlockGate (q : ℕ) (t : SturmMatrixTag) (count ec width block bit : ℕ)
    : AddressedGate :=
  .copy ((sturmRowArithmetic q t count ec width).width + (block * (2 ^ q * 2 ^ q) + bit))

/-- The gate reading a bit from the retained coefficient or scale blocks is polynomial-time
addressable. -/
theorem sturmSavedBlockGate_directory {q count ec width block bit : List Bool → ℕ}
    {t : List Bool → SturmMatrixTag} (hq : UnaryFn q)
    (hQ : FPPred (fun x => (t x).quotient = true))
    (hm : DirectoryNat (fun x => (t x).leftDegree))
    (hn : DirectoryNat (fun x => (t x).rightDegree))
    (hj : DirectoryNat (fun x => (t x).candidate))
    (hc : DirectoryNat count) (he : DirectoryNat ec) (hw : DirectoryNat width)
    (hb : DirectoryNat block) (hi : DirectoryNat bit) :
    DirectoryGate (fun x => sturmSavedBlockGate (q x) (t x) (count x) (ec x) (width x) (block x)
      (bit x)) :=
  let N := DirectoryNat.twoPow hq
  let A := sturmRowArithmeticDirectory hq hQ hm hn hj hc he hw
  .copy (A.width.add ((hb.mul (N.mul N)).add hi))

/-- A saved-block gate reads the original packed operand or scale bit at that address. -/
theorem sturmSavedBlockGate_eval {q vars : ℕ} (base count : ℕ)
    (t : SturmMatrixTag) (ec width : ℕ) (p r : (Coeff vars)[X]) (leftScale : Coeff vars)
    (block : Fin (2 * count + 1)) (bit : Fin (2 ^ q * 2 ^ q)) :
    let S := sturmScaledArithmeticFrame q t count ec width
    (sturmSavedBlockGate q t count ec width block.val bit.val).eval
      (S.contents (sturmScaledInputs base count t ec width p r leftScale) S.depth) =
      polynomialPrefixBits (radixWordPolynomial base
        (if block.val < 2 * count then
          if block.val < count then p.coeff block.val else r.coeff (block.val - count)
        else leftScale)) bit := by
  intro S
  let k : Fin (sturmScaledInputWidth q count) := ⟨block.val * (2 ^ q * 2 ^ q) + bit.val,
    block_address_lt block bit⟩
  change _ = _
  rw [sturmSavedBlockGate, AddressedGate.eval, sturmScaledInput_saved base count t ec width
    p r leftScale k]
  by_cases h : block.val < 2 * count
  · have hlt := block_address_lt (⟨block.val, h⟩ : Fin (2 * count)) bit
    simp only [sturmScaledInputBits, k, ite_eq_left h, ite_eq_left hlt]
    exact sturmCoefficientBits_block base count p r block.val bit
  · have hlast : block.val = 2 * count := by omega
    have hn : ¬ 2 * count * (2 ^ q * 2 ^ q) + bit.val < 2 * count * (2 ^ q * 2 ^ q) := by omega
    simp only [sturmScaledInputBits, k, hlast, ite_eq_right hn, lt_self_iff_false, ite_false,
      Nat.add_sub_cancel_left, dite_eq_left bit.isLt]

/-- Under the interpolation bounds, the gate reads the requested radix-encoded bit of the tagged row
value. -/
theorem sturmComputedRowGate_eval {q vars sampleBits : ℕ} (hq : 0 < q) (base count : ℕ)
    (t : SturmMatrixTag) (ht : t.order + 1 ≤ 2 ^ q)
    (hb : 1 < base) (heCount : base ^ vars + 1 ≤ 2 ^ q)
    (p r : (Coeff vars)[X]) (leftScale : Coeff vars) (hp : p.natDegree < count)
      (hr : r.natDegree < count)
    (hGrid : SturmGridBounds base t p r sampleBits)
    (hw : fixedScaleDivisionCapacity (integerGridDeterminantWidth (base ^ vars) sampleBits + 1)
      (integerGridDeterminantWidth (base ^ vars) sampleBits) < 2 ^ q)
    (output : Fin (2 ^ q)) (bit : Fin (2 ^ q * 2 ^ q)) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let S := sturmScaledArithmeticFrame q t count ec width
    (sturmComputedRowGate q output.val bit.val).eval
      (S.contents (sturmScaledInputs base count t ec width p r leftScale) S.depth) =
      polynomialPrefixBits (radixWordPolynomial base (t.rowValue p r (2 ^ q) output.val)) bit := by
  intro ec width S
  let A := sturmRowArithmetic q t count ec width
  let U := densePolynomialSumBank q q
  let i : Fin U.width := bit.castLE U.resultCount_le
  have hA : 2 ^ q * U.width ≤ A.width := le_max_right _ _
  let k : Fin A.width := ⟨output.val * U.width + i.val, (block_address_lt output i).trans_le hA⟩
  change S.contents (sturmScaledInputs base count t ec width p r leftScale) S.depth k.val = _
  exact (sturmScaledInput_core base count t ec width p r leftScale k).trans
    (sturmRowArithmetic_prefix hq base count t ht hb heCount p r hp hr hGrid hw output bit)

end RelativizedClasses
