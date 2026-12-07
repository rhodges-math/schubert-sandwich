import SchubertSandwich.Paper.ConditionalDecoder.SlabOrderedPowers
import SchubertSandwich.Paper.ConditionalDecoder.ShiftedCoefficientWord

/-! # Read the coefficient of one compact arithmetic gate -/

namespace Sandwich

open Complexity RelativizedClasses LinearProgramming PolynomialSystems

private def mantissaWord (sign : Bool) (bits : List Bool) : List Bool :=
  sign :: pair bits []

/-- A literal equation has the denominator at its output wire and the negated numerator
at the constant slot. Both are copied directly in packed form. -/
def constantGateCoefficientWord (out slot : ℕ) (literal : List Bool) : List Bool :=
  let numerator := pairFst (literal.drop 1)
  let denominator := pairSnd (literal.drop 1)
  if slot = 0 then
    mantissaWord (!(literal[0]?.getD false) && decide (Nat.fromBitsLE numerator ≠ 0)) numerator
  else if slot = out then mantissaWord false denominator
  else mantissaWord false []

private theorem binaryAddressEq_fpPred {A B : List Bool → List Bool} (ha : A ∈ FP) (hb : B ∈ FP) :
    FPPred (fun x => Nat.fromBitsLE (A x) = Nat.fromBitsLE (B x)) :=
  ((binaryAddressLt_fpPred ha hb).not.and (binaryAddressLt_fpPred hb ha).not).of_iff
    (fun _ => by omega)

/-- The constant branch uses two equality tests and the encoded rational fields. -/
theorem constantGateCoefficientWord_mem_FP {O S C : List Bool → List Bool}
    (ho : O ∈ FP) (hs : S ∈ FP) (hc : C ∈ FP) :
    (fun x => constantGateCoefficientWord (Nat.fromBitsLE (O x)) (Nat.fromBitsLE (S x))
      (C x)) ∈ FP := by
  have body := drop_mem_FP hc (UnaryFn.const 1)
  have num := mem_FP_comp body pairFst_mem_FP
  have den := mem_FP_comp body pairSnd_mem_FP
  have neg := (FPPred.getBit hc (UnaryFn.const 0)).not
  have nonzero := (binaryAddressEq_fpPred num (constFn_mem_FP [])).not
  have signed := FPPred.flag_mem_FP (neg.and nonzero)
  have numCode := Cobham.appendFn_mem_FP signed (mem_FP_pair num (constFn_mem_FP []))
  have denCode := Cobham.appendFn_mem_FP (constFn_mem_FP [false]) (mem_FP_pair den
    (constFn_mem_FP []))
  refine mem_FP_of_eq (FPPred.ite_mem_FP (binaryAddressEq_fpPred hs (constFn_mem_FP [])) numCode
    (FPPred.ite_mem_FP (binaryAddressEq_fpPred hs ho) denCode
      (constFn_mem_FP (mantissaWord false [])))) fun x => ?_
  simp [constantGateCoefficientWord, mantissaWord, show Nat.fromBitsLE [] = 0 from rfl]

private theorem neg_sign_bit (value : ℤ) :
    (!decide (value < 0) && decide (value.natAbs ≠ 0)) = decide (-value < 0) := by
  rcases lt_trichotomy value 0 with h | rfl | h
  · simp [h]
    exact h.le
  · decide
  · have h0 : value.natAbs ≠ 0 := by omega
    simp [not_lt_of_ge h.le, h0, h]

/-- Constant-gate metadata records the exact signed coefficient at every slot. -/
theorem constantGateCoefficientWord_spec (out slot : ℕ) (outPos : 0 < out) (q : ℚ) :
    constantGateCoefficientWord out slot (chartRationalWord q) =
      (⟨(q.den : ℤ) * (if slot = out then 1 else 0) - (if slot = 0 then q.num else 0), 0⟩
        : ShiftedCoefficient).code := by
  by_cases h0 : slot = 0
  · subst slot
    simp only [constantGateCoefficientWord, chartRationalWord, List.drop_succ_cons, List.drop_zero,
      pairFst_pair, pairSnd_pair, ite_true, List.getElem?_cons_zero, Option.getD_some,
      Nat.fromBitsLE_bits, show ¬0 = out from (Nat.ne_of_gt outPos).symm, ite_false, mul_zero,
      zero_sub, mantissaWord, ShiftedCoefficient.code, Int.natAbs_neg]
    rw [neg_sign_bit]
    rfl
  by_cases ho : slot = out
  · subst slot
    simp [constantGateCoefficientWord, Nat.ne_of_gt outPos, chartRationalWord, mantissaWord,
      ShiftedCoefficient.code]
  · simp [constantGateCoefficientWord, h0, ho, mantissaWord, ShiftedCoefficient.code]

/-- If and only if predicates have short binary encodings, any fixed three-input truth table
produces a polynomial-time word. -/
theorem threeTests_mem_FP {A B C : List Bool → Prop} [DecidablePred A] [DecidablePred B]
    [DecidablePred C] (ha : FPPred A) (hb : FPPred B) (hc : FPPred C)
    (f : Bool → Bool → Bool → List Bool) :
    (fun z => f (decide (A z)) (decide (B z)) (decide (C z))) ∈ FP := by
  have third (x y : Bool) : (fun z => f x y (decide (C z))) ∈ FP := by
    refine mem_FP_of_eq (FPPred.ite_mem_FP hc (constFn_mem_FP (f x y true))
      (constFn_mem_FP (f x y false))) (fun z => ?_)
    by_cases h : C z <;> simp [h]
  have second (x : Bool) : (fun z => f x (decide (B z)) (decide (C z))) ∈ FP := by
    refine mem_FP_of_eq (FPPred.ite_mem_FP hb (third x true) (third x false)) (fun z => ?_)
    by_cases h : B z <;> simp [h]
  refine mem_FP_of_eq (FPPred.ite_mem_FP ha (second true) (second false)) (fun z => ?_)
  by_cases h : A z <;> simp [h]

private def smallMantissa (flags : Bool → Bool → Bool → ℤ) (x y z : Bool) : List Bool :=
  ({ mantissa := flags x y z, shift := 0 } : ShiftedCoefficient).code

private def gateAddMantissa (out first second : Bool) : ℤ :=
  (out.toNat : ℤ) - (first.toNat + second.toNat)

private def gateSubMantissa (out first second : Bool) : ℤ :=
  (out.toNat : ℤ) - ((first.toNat : ℤ) - second.toNat)

private def gateDifferenceMantissa (out product _ : Bool) : ℤ :=
  (out.toNat : ℤ) - product.toNat

/-- The ternary powers identify a gate's three possible wires. Arithmetic contributions
of equal operand wires are combined even when both operands name the same register. -/
def arithmeticGateCoefficientWord (gate : List Bool) (slot out left right : ℕ) : List Bool :=
  let o := decide (slot = out)
  let a := decide (slot = left)
  let b := decide (slot = right)
  if gate.take 3 = [false, false, false] then constantGateCoefficientWord out slot (gate.drop 3)
  else if gate.take 3 = [true, false, false] then smallMantissa gateAddMantissa o a b
  else if gate.take 3 = [false, true, false] then smallMantissa gateSubMantissa o a b
  else if gate.take 3 = [true, true, false] then
    smallMantissa gateDifferenceMantissa o (decide (slot = left + right)) false
  else smallMantissa gateDifferenceMantissa (decide (slot = out + right)) a false

/-- Each dense address requires only the local gate and the two short operand indices. -/
theorem arithmeticGateCoefficientWord_mem_FP {G S O A B : List Bool → List Bool}
    (hg : G ∈ FP) (hs : S ∈ FP) (ho : O ∈ FP) (ha : A ∈ FP) (hb : B ∈ FP) :
    (fun x => arithmeticGateCoefficientWord (G x) (Nat.fromBitsLE (S x)) (Nat.fromBitsLE (O x))
      (Nat.fromBitsLE (A x)) (Nat.fromBitsLE (B x))) ∈ FP := by
  have head := take_mem_FP hg (UnaryFn.const 3)
  have tag (t : List Bool) := FPPred.eqString head (constFn_mem_FP t)
  have body := drop_mem_FP hg (UnaryFn.const 3)
  have out := binaryAddressEq_fpPred hs ho
  have first := binaryAddressEq_fpPred hs ha
  have second := binaryAddressEq_fpPred hs hb
  have leftRight := slabQuadraticSlot_fpPred hs ha hb
  have outRight := slabQuadraticSlot_fpPred hs ho hb
  have c := constantGateCoefficientWord_mem_FP ho hs body
  have a := threeTests_mem_FP out first second (smallMantissa gateAddMantissa)
  have s := threeTests_mem_FP out first second (smallMantissa gateSubMantissa)
  have z : FPPred (fun _ : List Bool => False) :=
    (FPPred.eqString (constFn_mem_FP []) (constFn_mem_FP [true])).of_iff (by simp)
  have m := threeTests_mem_FP out leftRight z (smallMantissa gateDifferenceMantissa)
  have d := threeTests_mem_FP outRight first z (smallMantissa gateDifferenceMantissa)
  exact FPPred.ite_mem_FP (tag [false, false, false]) c (FPPred.ite_mem_FP (tag [true,
    false, false]) a
    (FPPred.ite_mem_FP (tag [false, true, false]) s (FPPred.ite_mem_FP (tag [true, true,
      false]) m d)))

/-- Resolve a gate's two variable references against the global slab ordering. -/
def slabGateCoefficientWord (coordinates dimension count gateIndex slot : ℕ) (gate : List Bool)
    : List Bool :=
  let power := slabWirePower coordinates dimension count
  arithmeticGateCoefficientWord gate slot (power (true :: gateIndex.bits))
    (power (pairFst (gate.drop 3))) (power (pairSnd (gate.drop 3)))

/-- The gate-local static coefficient reader operates on polynomial-size metadata. -/
theorem slabGateCoefficientWord_mem_FP {N D Count : List Bool → ℕ} {I S G : List Bool → List Bool}
    (hn : UnaryFn N) (hd : UnaryFn D) (hc : UnaryFn Count)
    (hi : I ∈ FP) (hs : S ∈ FP) (hg : G ∈ FP) :
    (fun x => slabGateCoefficientWord (N x) (D x) (Count x)
      (Nat.fromBitsLE (I x)) (Nat.fromBitsLE (S x)) (G x)) ∈ FP := by
  have hI : (fun x => (Nat.fromBitsLE (I x)).bits) ∈ FP :=
    mem_FP_of_eq (binaryAddressAdd_mem_FP hi (constFn_mem_FP [])) fun x =>
      congrArg Nat.bits (Nat.add_zero (Nat.fromBitsLE (I x)))
  have hOut := Cobham.appendFn_mem_FP (constFn_mem_FP [true]) hI
  have hBody := drop_mem_FP hg (UnaryFn.const 3)
  have hA := mem_FP_comp hBody pairFst_mem_FP
  have hB := mem_FP_comp hBody pairSnd_mem_FP
  have hresult := arithmeticGateCoefficientWord_mem_FP hg hs
    (slabWirePower_bits_mem_FP hn hd hc hOut) (slabWirePower_bits_mem_FP hn hd hc hA)
    (slabWirePower_bits_mem_FP hn hd hc hB)
  refine mem_FP_of_eq hresult fun x => ?_
  simp only [slabGateCoefficientWord, Function.comp_apply, Nat.fromBitsLE_bits,
    List.singleton_append]

open RealAlgebraicSets

variable {ι : Type*} [Fintype ι] {f d : ℕ} (p : TargetRationalProgram ι)

local notation "K" => Fintype.card (TargetSlabWires (d := d) p)
local notation "numVars" => (f + (d + d) + p.size)

/-- Typed arithmetic gate wires retain the same ternary power as their serialized labels. -/
theorem slabProgramWirePower_spec (free : ι ≃ Fin f) (w : ι ⊕ Fin p.size) :
    slabWirePower f d numVars (indexedChartWire (fun a => (free a).val) w) =
      3 ^ (slabReindexWires (d := d) p free (targetSlabAtomWire p
        (Sum.map Sum.inl id w))).val := by
  let v : TargetSlabWires (d := d) p := Sum.map Sum.inl id w
  rw [slabWirePower, slabWireNumber_spec free p w,
    min_eq_left (slabWireOrder (d := d) free p v).isLt.le]
  rw [slabReindexWires, canonicalSlabWire_renaming]
  rfl

omit [Fintype ι] in
private theorem indexedChartWire_gateInput (free : ι ≃ Fin f) (i : Fin p.size) (w : ι ⊕ Fin i.val) :
    indexedChartWire (fun a => (free a).val) (p.wire id i w) =
      indexedChartWire (fun a => (free a).val) w := by
  cases w <;> rfl

omit [Fintype ι] in
/-- The gate reader uses its wire addresses and the linear and quadratic slot tests.
Additional wires elsewhere in the formula have no effect on a gate coefficient. -/
theorem slabGateCoefficientWord_of_tests {ν : Type*} [DecidableEq ν]
    (free : ι ≃ Fin f) (literals : RationalProgramLiterals p) (i : Fin p.size) (slot : ℕ)
    (wire : TargetSlabWires (d := d) p → ν) (exponent : ν → ℕ) (e : ν →₀ ℕ)
    (positions : ∀ w : ι ⊕ Fin p.size,
      slabWirePower f d numVars (indexedChartWire (fun a => (free a).val) w) =
        3 ^ exponent (wire (Sum.map Sum.inl id w)))
    (hZero : 0 = e ↔ slot = 0)
    (hLinear : ∀ w, linearWireCoefficient e w =
      ((decide (slot = 3 ^ exponent w)).toNat : ℤ))
    (hQuadratic : ∀ w z, quadraticWireCoefficient e w z =
      ((decide (slot = 3 ^ exponent w + 3 ^ exponent z)).toNat : ℤ)) :
    let gate := chartArithmeticGateWord (fun a => (free a).val) (literals.literal i) (p.gate i)
    slabGateCoefficientWord f d numVars i.val slot gate =
      (⟨integralGateCoefficient p wire literals.literal Sum.inl i e, 0⟩ :
        ShiftedCoefficient).code := by
  let power := slabWirePower f d numVars
  let read := wire ∘ p.wire Sum.inl i
  have hOut : power (true :: i.val.bits) = 3 ^ exponent (wire (.inr i)) := by
    exact positions (.inr i)
  have hRead (j : ι ⊕ Fin i.val) :
      power (indexedChartWire (fun a => (free a).val) j) = 3 ^ exponent (read j) := by
    rw [← indexedChartWire_gateInput p free i j]
    refine (positions (p.wire id i j)).trans ?_
    cases j <;> rfl
  cases hg : p.gate i
  · simp only [hg, chartArithmeticGateWord, slabGateCoefficientWord, arithmeticGateCoefficientWord,
      integralGateCoefficient]
    change constantGateCoefficientWord (power (true :: i.val.bits)) slot
      (chartRationalWord (literals.literal i)) =
      ({ mantissa := (literals.literal i).den * linearWireCoefficient e (wire (.inr i)) -
        (if 0 = e then (literals.literal i).num else 0), shift := 0 } : ShiftedCoefficient).code
    have hp : 0 < (3 : ℕ) ^ exponent (wire (.inr i)) := Nat.pow_pos (by decide)
    rw [hOut, constantGateCoefficientWord_spec _ _ hp, hLinear]
    simp only [hZero]
    split <;> rename_i he <;> simp [he]
  · simp [hg, chartArithmeticGateWord, slabGateCoefficientWord, arithmeticGateCoefficientWord,
      integralGateCoefficient, hOut, hRead, hLinear, gateAddMantissa, smallMantissa, power,
        read]
  · simp [hg, chartArithmeticGateWord, slabGateCoefficientWord, arithmeticGateCoefficientWord,
      integralGateCoefficient, hOut, hRead, hLinear, gateSubMantissa, smallMantissa, power,
        read]
  · simp [hg, chartArithmeticGateWord, slabGateCoefficientWord, arithmeticGateCoefficientWord,
      integralGateCoefficient, hOut, hRead, hLinear, hQuadratic, gateDifferenceMantissa,
      smallMantissa, power, read]
  · simp [hg, chartArithmeticGateWord, slabGateCoefficientWord, arithmeticGateCoefficientWord,
      integralGateCoefficient, hOut, hRead, hLinear, hQuadratic, gateDifferenceMantissa,
      smallMantissa, power, read]

/-- The gate reader's packed answer is the exact signed static coefficient. -/
theorem slabGateCoefficientWord_spec (free : ι ≃ Fin f) (literals : RationalProgramLiterals p)
    (i : Fin p.size) {slot : ℕ} (h : slot < 3 ^ (K + 1)) :
    let gate := chartArithmeticGateWord (fun a => (free a).val) (literals.literal i) (p.gate i)
    slabGateCoefficientWord f d numVars i.val slot gate =
      ({ mantissa := integralGateCoefficient p (targetSlabAtomWire (d := d) p) literals.literal
          Sum.inl i (slabOrderedMonomial p free slot), shift := 0 } : ShiftedCoefficient).code :=
  slabGateCoefficientWord_of_tests p free literals i slot (targetSlabAtomWire (d := d) p)
    (fun w => (slabReindexWires p free w).val) (slabOrderedMonomial p free slot)
    (slabProgramWirePower_spec p free)
    (eq_comm.trans (slabOrderedMonomial_eq_zero (d := d) p free h))
    (linearWireCoefficient_address p free h) (quadraticWireCoefficient_address p free h)

end Sandwich
