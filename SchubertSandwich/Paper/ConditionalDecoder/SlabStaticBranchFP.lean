import SchubertSandwich.Paper.ConditionalDecoder.ChartAppendTableSpec
import SchubertSandwich.Paper.ConditionalDecoder.ChartProgramFP
import SchubertSandwich.Paper.ConditionalDecoder.SlabPackedStaticCode
import SchubertSandwich.Paper.ConditionalDecoder.SlabShiftWords
import SchubertSandwich.Paper.ConditionalDecoder.SlabAtomRouter

/-! # Uniform sparse coefficient branches, including malformed binary addresses -/

noncomputable section

namespace Sandwich

open Complexity Encodings PolynomialSystems RelativizedClasses

/-- Read a gate descriptor by saturating its numerical address at the end of the table. -/
def chartGateAtAddress (gates address : List Bool) : List Bool :=
  bitstringListAt gates (min (Nat.fromBitsLE address) (pairFst gates).length)

/-- The numeric loop never scans farther than the materialized descriptor table. -/
theorem chartGateAtAddress_mem_FP {G A : List Bool → List Bool} (hg : G ∈ FP) (ha : A ∈ FP) :
    (fun x => chartGateAtAddress (G x) (A x)) ∈ FP :=
  bitstringListAt_mem_FP hg (UnaryFn.fromBitsLE_min ha (UnaryFn.length (mem_FP_comp hg
    pairFst_mem_FP)))

/-- A finite gate number is read unchanged by the saturated address reader. -/
theorem chartGateAtAddress_spec {ι : Type*} {p : TargetRationalProgram ι}
    (index : ι → ℕ) (literals : RationalProgramLiterals p) (i : Fin p.size) :
    chartGateAtAddress (chartProgramWord index literals) i.val.bits =
      chartArithmeticGateWord index (literals.literal i) (p.gate i) := by
  simpa only [chartGateAtAddress, chartProgramWord_count, Nat.fromBitsLE_bits, min_eq_left
    i.isLt.le] using
    chartProgramWord_get index literals i

/-- Determine the mantissa and shift from the normal coordinate and its sign. -/
theorem slabMaximumBranch_mem_FP {F I : List Bool → ℕ} {Slot Shift : List Bool → List Bool}
    (hf : UnaryFn F) (hi : UnaryFn I) (hs : Slot ∈ FP) (hk : Shift ∈ FP)
    {negative : List Bool → Prop} [DecidablePred negative] (hn : FPPred negative) :
    (fun x => slabMaximumWord (Nat.fromBitsLE (Slot x))
      (3 ^ (F x + I x)) (Nat.fromBitsLE (Shift x)) (decide (negative x))) ∈ FP := by
  have normal := unaryPowThree_bits_mem_FP (hf.add hi)
  simpa only [Nat.fromBitsLE_bits] using slabMaximumWord_mem_FP hs normal hk hn

/-- A chart box bound uses only the translated coordinate variable and its endpoint flag. -/
theorem slabBoxBranch_mem_FP {I : List Bool → ℕ} {Slot Shift : List Bool → List Bool}
    (hi : UnaryFn I) (hs : Slot ∈ FP) (hk : Shift ∈ FP) {upper negative : List Bool → Prop}
    [DecidablePred upper] [DecidablePred negative] (hu : FPPred upper) (hn : FPPred negative) :
    (fun x => slabBoxWord (Nat.fromBitsLE (Slot x)) (3 ^ I x) (Nat.fromBitsLE (Shift x))
      (decide (upper x)) (decide (negative x))) ∈ FP := by
  have power := unaryPowThree_bits_mem_FP hi
  simpa only [Nat.fromBitsLE_bits] using slabBoxWord_mem_FP hs power hk hu hn

/-- The endpoint atom uses the target output, slack, and free variable addresses. -/
theorem slabEndpointBranch_mem_FP {F D G O P : List Bool → ℕ} {Slot Full Radius : List Bool
    → List Bool}
    (hf : UnaryFn F) (hd : UnaryFn D) (hg : UnaryFn G) (ho : UnaryFn O) (hp : UnaryFn P)
    (hs : Slot ∈ FP) (hk : Full ∈ FP) (hr : Radius ∈ FP) :
    (fun x => slabEndpointWord (Nat.fromBitsLE (Slot x))
      (3 ^ (F x + (D x + D x) + O x)) (3 ^ (F x + (D x + P x))) (3 ^ (F x + (D x + D x) + G x))
      (Nat.fromBitsLE (Full x)) (Nat.fromBitsLE (Radius x))) ∈ FP := by
  have base := hf.add (hd.add hd)
  have a := unaryPowThree_bits_mem_FP (base.add ho)
  have b := unaryPowThree_bits_mem_FP (hf.add (hd.add hp))
  have y := unaryPowThree_bits_mem_FP (base.add hg)
  simpa only [Nat.fromBitsLE_bits] using slabEndpointWord_mem_FP hs a b y hk hr

/-- Away from the constant slot, the off-pivot atom reads only the output and slack addresses. -/
theorem slabOffPivotBranch_mem_FP {F D O I : List Bool → ℕ} {Slot Full Width : List Bool →
    List Bool}
    (hf : UnaryFn F) (hd : UnaryFn D) (ho : UnaryFn O) (hi : UnaryFn I)
    (hs : Slot ∈ FP) (hk : Full ∈ FP) (hw : Width ∈ FP) :
    (fun x => slabOffPivotWord (Nat.fromBitsLE (Slot x))
      (3 ^ (F x + (D x + D x) + O x)) (3 ^ (F x + (D x + I x)))
      (Nat.fromBitsLE (Full x)) (Nat.fromBitsLE (Width x))) ∈ FP := by
  have a := unaryPowThree_bits_mem_FP ((hf.add (hd.add hd)).add ho)
  have b := unaryPowThree_bits_mem_FP (hf.add (hd.add hi))
  simpa only [Nat.fromBitsLE_bits] using slabOffPivotWord_mem_FP hs a b hk hw

/-- The normal row is computed by one bounded count over target coordinates. -/
theorem slabDerivativeBranch_mem_FP {F D : List Bool → ℕ} {Slot Radius Full : List Bool → List Bool}
    {G : List Bool → ℕ → ℕ} (hf : UnaryFn F) (hd : UnaryFn D) (hs : Slot ∈ FP)
    (hr : Radius ∈ FP) (hk : Full ∈ FP)
    (hg : UnaryFn (fun x => G (pairFst x) (pairSnd x).length))
    {upper : List Bool → Prop} [DecidablePred upper] (hu : FPPred upper) :
    (fun x => slabRowCoefficientWord (Nat.fromBitsLE (Slot x)) (D x)
      (slabRowMultiplicity (D x) (Nat.fromBitsLE (Slot x)) (fun i => 3 ^ (F x + i))
        (fun i => 3 ^ (F x + (D x + D x) + G x i)))
      (Nat.fromBitsLE (Radius x)) (Nat.fromBitsLE (Full x)) (decide (upper x))) ∈ FP := by
  let N x i := (3 : ℕ) ^ (F x + i)
  let E x i := (3 : ℕ) ^ (F x + (D x + D x) + G x i)
  have hn : (fun x => (N (pairFst x) (pairSnd x).length).bits) ∈ FP :=
    unaryPowThree_bits_mem_FP ((hf.comp pairFst_mem_FP).add (UnaryFn.length pairSnd_mem_FP))
  have he : (fun x => (E (pairFst x) (pairSnd x).length).bits) ∈ FP :=
    unaryPowThree_bits_mem_FP (((hf.add (hd.add hd)).comp pairFst_mem_FP).add hg)
  have hslot : (fun x => (Nat.fromBitsLE (Slot x)).bits) ∈ FP :=
    mem_FP_of_eq (binaryAddressAdd_mem_FP hs (constFn_mem_FP [])) fun _ => rfl
  have count := slabRowMultiplicity_unary (N := N) (G := E) hd hslot hn he
  have res := slabRowCoefficientWord_mem_FP hs (bits_mem_FP hd) (bits_mem_FP count) hr hk hu
  simpa only [Nat.fromBitsLE_bits, N, E] using res

/-- Each bin compares the same coefficient slot against one doubled wire exponent. -/
theorem slabBinBranch_mem_FP {F D I : List Bool → ℕ} {Slot Shift Full : List Bool → List Bool}
    (hf : UnaryFn F) (hd : UnaryFn D) (hi : UnaryFn I) (hs : Slot ∈ FP)
    (hk : Shift ∈ FP) (hfull : Full ∈ FP)
    {slack lower empty : List Bool → Prop} [DecidablePred slack] [DecidablePred lower]
    [DecidablePred empty] (hv : FPPred slack) (hl : FPPred lower) (he : FPPred empty) :
    (fun x => let w := 3 ^ (if slack x then F x + (D x + I x) else F x + I x)
      slabBinWord (Nat.fromBitsLE (Slot x)) (w + w) (Nat.fromBitsLE (Shift x))
        (Nat.fromBitsLE (Full x)) (decide (lower x)) (decide (empty x))) ∈ FP := by
  have exponent := UnaryFn.ite hv (hf.add (hd.add hi)) (hf.add hi)
  have power := unaryPowThree_bits_mem_FP exponent
  have pairPower := binaryAddressAdd_mem_FP power power
  have res := slabBinWord_mem_FP hs pairPower hk hfull hl he
  simpa only [Nat.fromBitsLE_bits] using res

end Sandwich
