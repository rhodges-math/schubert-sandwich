import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelDerivative
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.PartialDerivative
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Convolution

/-! # Partial derivative by shifted coefficient reads and parallel multiplication -/

namespace RelativizedClasses

open PolynomialSystems Polynomial Complexity
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The two operands are the shifted coefficient and the incremented
exponent digit. Out-of-range coefficients are represented by zero. -/
def radixDerivativeRoute (q count base stride wire : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let P := (productSchedule q).width
  let j := wire / P
  let b := wire % P
  let factor := j / stride % base + 1
  if j < count ∧ factor < base then
    if b < N then
      if j + stride < N then .copy ((j + stride) * N + b) else .constant false
    else if b < 2 * N then .constant (factor.testBit (b - N)) else .constant false
  else .constant false

/-- For each target coefficient, multiply the shifted input word by the corresponding radix exponent
digit. -/
abbrev radixDerivativeProductBank (q count base stride : ℕ) : LayerSchedule :=
  (bitSource (2 ^ q * 2 ^ q)).routeInto ((productSchedule q).replicate (2 ^ q))
    (radixDerivativeRoute q count base stride)

/-- Gather the modular derivative coefficients in a contiguous polynomial prefix. -/
abbrev radixDerivativeSchedule (q count base stride : ℕ) : LayerSchedule :=
  (radixDerivativeProductBank q count base stride).routeInto (bitSource (2 ^ q * 2 ^ q))
    (fun wire => .copy (wire / 2 ^ q * (productSchedule q).width + wire % 2 ^ q))

private def radixDerivativeInputs {q : ℕ} (count base stride : ℕ) (p : (Word q)[X])
    (j : Fin (2 ^ q)) : Fin (productSchedule q).literalCount → Bool :=
  let a := j.val / stride % base + 1
  if j.val < count ∧ a < base then
    carryInputs (modularBit (p.coeff (j.val + stride))) (modularBit (a : Word q))
  else fun _ => false

private theorem radixDerivativeRoute_pack {q : ℕ} (count base stride : ℕ) (p : (Word q)[X])
    (hp : p.natDegree < 2 ^ q) :
    (fun wire : Fin ((productSchedule q).replicate (2 ^ q)).literalCount =>
      (radixDerivativeRoute q count base stride wire.val).eval
        ((bitSource _).contents (polynomialPrefixBits p) 0)) =
      (productSchedule q).packBlocks (radixDerivativeInputs count base stride p) := by
  funext wire
  obtain ⟨j, b, hw⟩ := exists_block_address wire
  let a := j.val / stride % base + 1
  simp only [hw, radixDerivativeRoute, LayerSchedule.packBlocks, block_address_div j b,
    block_address_mod j b, radixDerivativeInputs]
  by_cases h : j.val < count ∧ a < base
  · rw [ite_eq_left h]
    by_cases hB : b.val < 2 * 2 ^ q
    · rw [dite_eq_left hB, ite_eq_left h]
      by_cases hb : b.val < 2 ^ q
      · rw [ite_eq_left hb, carryInputs, dite_eq_left hb]
        by_cases hj : j.val + stride < 2 ^ q
        · rw [ite_eq_left hj, AddressedGate.eval]
          let k := polynomialPrefixAddress (⟨j.val + stride, hj⟩ : Fin (2 ^ q)) ⟨b.val, hb⟩
          exact (bitSource_contents (polynomialPrefixBits p) k).trans (polynomialPrefixBits_at
            p _ _)
        · rw [ite_eq_right hj, AddressedGate.eval,
            coeff_eq_zero_of_natDegree_lt (hp.trans_le (le_of_not_gt hj))]
          simp only [modularBit, ZMod.val_zero, Nat.zero_testBit]
      · rw [ite_eq_right hb, ite_eq_left hB, AddressedGate.eval, carryInputs, dite_eq_right hb,
          modularBit_natCast]
    · have hb : ¬ b.val < 2 ^ q := by omega
      rw [dite_eq_right hB, ite_eq_right hb, ite_eq_right hB, AddressedGate.eval]
  · rw [ite_eq_right h, AddressedGate.eval]
    split <;> rfl

/-- One dense word is the corresponding shifted coefficient multiplied by its digit. -/
theorem radixDerivativeSchedule_eval {q : ℕ} (count base stride : ℕ)
    (p : (Word q)[X]) (hp : p.natDegree < 2 ^ q) (j b : Fin (2 ^ q)) :
    (radixDerivativeSchedule q count base stride).circuit.eval (polynomialPrefixBits p)
      (polynomialPrefixAddress j b) =
      modularBit (if j.val < count ∧ j.val / stride % base + 1 < base then
        p.coeff (j.val + stride) * ((j.val / stride % base + 1 : ℕ) : Word q) else 0) b := by
  let P := productSchedule q
  let k : Fin P.width := b.castLE P.resultCount_le
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents,
    polynomialPrefixAddress, block_address_div j b, block_address_mod j b, AddressedGate.eval,
    LayerSchedule.routeInto_contents, radixDerivativeRoute_pack _ _ _ p hp]
  change (P.replicate (2 ^ q)).contents (P.packBlocks (radixDerivativeInputs count base stride p))
    P.depth (j.val * P.width + k.val) = _
  refine (P.replicate_contents _ P.depth j k).trans ((P.eval_eq_contents _ b).symm.trans ?_)
  by_cases h : j.val < count ∧ j.val / stride % base + 1 < base
  · rw [radixDerivativeInputs, ite_eq_left h, ite_eq_left h]
    exact productSchedule_eval (q := q) _ _ b
  · have hzero : (fun _ : Fin P.literalCount => false) =
        carryInputs (modularBit (0 : Word q)) (modularBit (0 : Word q)) := by
      funext i
      simp only [carryInputs, modularBit, ZMod.val_zero, Nat.zero_testBit, dite_eq_ite, ite_self]
    rw [radixDerivativeInputs, ite_eq_right h, ite_eq_right h, hzero]
    simpa only [mul_zero] using (productSchedule_eval (q := q) 0 0 b)

/-- The complete derivative routing only uses compact shift and digit addresses. -/
theorem radixDerivativeScheduleDirectory {q count base stride : List Bool → ℕ}
    (hq : UnaryFn q) (hc : DirectoryNat count) (hb : DirectoryNat base)
    (hs : DirectoryNat stride) :
    LayerDirectory (fun x => radixDerivativeSchedule (q x) (count x) (base x) (stride x)) := by
  let N := DirectoryNat.twoPow hq
  let P := productDirectory hq
  apply ((LayerDirectory.source (N.mul N)).routeInto (P.replicate N) ?_).routeInto
    (LayerDirectory.source (N.mul N))
  · intro shape layer wire hx _ hi
    exact .copy (((hi.div (N.comp hx)).mul (P.width.comp hx)).add (hi.mod (N.comp hx)))
  · intro shape layer wire hx _ hi
    let w := N.comp hx
    let j := hi.div (P.width.comp hx)
    let b := hi.mod (P.width.comp hx)
    let offset := hs.comp hx
    let radix := hb.comp hx
    let factor := (((j.div offset).mod radix).add (DirectoryNat.constant 1))
    exact .branch ((j.lt (hc.comp hx)).and (factor.lt radix))
      (.branch (b.lt w)
        (.branch ((j.add offset).lt w) (.copy ((((j.add offset).mul w).add b)))
          (DirectoryGate.constant false))
        (.branch (b.lt ((DirectoryNat.constant 2).mul w)) (.test (factor.testBit (b.sub w)))
          (DirectoryGate.constant false))) (DirectoryGate.constant false)

/-- With the radix coefficient convention, the schedule differentiates with respect
to the variable whose monomial stride is given. -/
theorem radixDerivativeSchedule_partial {q n base : ℕ} (hb : 1 < base) (hC : base ^ n ≤ 2 ^ q)
    (p : MvPolynomial (Fin n) ℤ) (hp : p.totalDegree < base)
    (i : Fin n) (j : Fin (base ^ n)) (b : Fin (2 ^ q)) :
    (radixDerivativeSchedule q (base ^ n) base (base ^ i.val)).circuit.eval
      (polynomialPrefixBits (radixWordPolynomial base p)) (polynomialPrefixAddress
        (j.castLE hC) b) =
      modularBit ((radixWordPolynomial (q := q) base (MvPolynomial.pderiv i p)).coeff j.val) b := by
  have hP : (radixWordPolynomial (q := q) base p).natDegree < 2 ^ q :=
    Polynomial.natDegree_map_le.trans_lt ((natDegree_radixPolynomial_lt base hb p hp).trans_le hC)
  rw [radixDerivativeSchedule_eval _ _ _ _ hP]
  simp only [radixWordPolynomial, Polynomial.coeff_map]
  rw [coeff_radixPartialDerivative hb p hp i j]
  simp only [Fin.val_castLE, j.isLt, true_and]
  split
  · simp only [map_mul, map_natCast]
  · simp only [map_zero]

end RelativizedClasses
