import SchubertSandwich.Paper.SignedCoefficientTraceChecks

/-! # Joint verification of the three signed paths

The two factor paths start at the staircase. Their final states determine the input to
the coefficient path by adding exponents and multiplying signs. Acceptance requires
the prescribed sign and constant monomial at the last state.
-/

noncomputable section

namespace Sandwich

open Encodings Complexity

/-- The bit length of the selected phase on this input. -/
def dividedPayloadBits (word : Fin 3) (z : List Bool) : ℕ :=
  dividedPhaseBits (inputDimension z) (dividedWordLength word z)

/-- The first bit of the selected phase within the certificate. -/
def dividedPayloadOffset (word : Fin 3) (z : List Bool) : ℕ :=
  if word.val = 0 then 0 else if word.val = 1 then dividedPayloadBits 0 z
  else dividedPayloadBits 0 z + dividedPayloadBits 1 z

/-- Extract a phase by its length and offset, with no delimiting bits. -/
def dividedPayload (word : Fin 3) (z bits : List Bool) : List Bool :=
  (bits.drop (dividedPayloadOffset word z)).take (dividedPayloadBits word z)

/-- A complete certificate concatenates the checkpoint bits of the three phases. -/
def dividedWitnessLength (z : List Bool) : ℕ :=
  dividedPayloadBits 0 z + dividedPayloadBits 1 z + dividedPayloadBits 2 z

private theorem dividedPayloadBits_unary (word : Fin 3) {Z : List Bool → List Bool}
    (hZ : Z ∈ FP) : UnaryFn (fun z => dividedPayloadBits word (Z z)) :=
  dividedPhaseBits_unary (inputDimension_unary hZ) (dividedWordLength_unary word hZ)

/-- The required certificate length is a unary polynomial-time number. -/
theorem dividedWitnessLength_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn (fun z => dividedWitnessLength (Z z)) :=
  ((dividedPayloadBits_unary 0 hZ).add (dividedPayloadBits_unary 1 hZ)).add
    (dividedPayloadBits_unary 2 hZ)

private theorem dividedPayloadOffset_unary (word : Fin 3) {Z : List Bool → List Bool}
    (hZ : Z ∈ FP) : UnaryFn (fun z => dividedPayloadOffset word (Z z)) := by
  fin_cases word
  · exact UnaryFn.const 0
  · exact dividedPayloadBits_unary 0 hZ
  · exact (dividedPayloadBits_unary 0 hZ).add (dividedPayloadBits_unary 1 hZ)

private theorem dividedPayload_mem_FP (word : Fin 3) {Z Bits : List Bool → List Bool}
    (hZ : Z ∈ FP) (hbits : Bits ∈ FP) : (fun z => dividedPayload word (Z z) (Bits z)) ∈ FP :=
  take_mem_FP (drop_mem_FP hbits (dividedPayloadOffset_unary word hZ))
    (dividedPayloadBits_unary word hZ)

/-- Check signs and exponents at the junctions of the three phase traces. -/
def DividedTraceJunctions (negative : Bool) (z bits : List Bool) : Prop :=
  let n := inputDimension z
  let first := dividedPhaseCell n (dividedPayload 0 z bits)
  let second := dividedPhaseCell n (dividedPayload 1 z bits)
  let last := dividedPhaseCell n (dividedPayload 2 z bits)
  let i := dividedWordLength 0 z
  let j := dividedWordLength 1 z
  let k := dividedWordLength 2 z
  first 0 1 = 0 ∧ second 0 1 = 0 ∧
    last 0 1 = (Bool.xor (decide (first i 1 = 1)) (decide (second j 1 = 1))).toNat ∧
    last k 1 = negative.toNat ∧ ∀ r < n,
      first 0 (r + 2) = n - 1 - r ∧ second 0 (r + 2) = n - 1 - r ∧
        last 0 (r + 2) = first i (r + 2) + second j (r + 2) ∧ last k (r + 2) = 0

private theorem xor_signs_unary {A B : List Bool → ℕ} (ha : UnaryFn A) (hb : UnaryFn B) :
    UnaryFn (fun z => (Bool.xor (decide (A z = 1)) (decide (B z = 1))).toNat) := by
  let one := UnaryFn.const 1
  let zero := UnaryFn.const 0
  let signA := FPPred.eq ha one
  let signB := FPPred.eq hb one
  refine (UnaryFn.ite signA (UnaryFn.ite signB zero one) (UnaryFn.ite signB one zero)).of_eq ?_
  intro z
  by_cases h₁ : A z = 1 <;> by_cases h₂ : B z = 1 <;> simp [h₁, h₂]

private theorem dividedTraceJunctions_fp (negative : Bool) {Z Bits : List Bool → List Bool}
    (hZ : Z ∈ FP) (hbits : Bits ∈ FP) :
    FPPred (fun z => DividedTraceJunctions negative (Z z) (Bits z)) := by
  have hn := inputDimension_unary hZ
  have hl (word : Fin 3) := dividedWordLength_unary word hZ
  have hread (word : Fin 3) := dividedPayload_mem_FP word hZ hbits
  have hz := UnaryFn.const 0
  have h1 := UnaryFn.const 1
  have hsgn₀ := dividedPhaseCell_unary hn (hread 0) hz h1
  have hsgn₁ := dividedPhaseCell_unary hn (hread 1) hz h1
  have hsgn₂ := dividedPhaseCell_unary hn (hread 2) hz h1
  have hs (word : Fin 3) := dividedPhaseCell_unary hn (hread word) (hl word) h1
  have hn' := hn.comp pairFst_mem_FP
  have hentry (word : Fin 3) {R : List Bool → ℕ} (hR : UnaryFn R) :=
    dividedPhaseCell_unary hn' (mem_FP_comp pairFst_mem_FP (hread word))
      (hR.comp pairFst_mem_FP) (UnaryFn.index.add (UnaryFn.const 2))
  have hstair := (hn'.sub h1).sub UnaryFn.index
  have hfirst := FPPred.eq (hentry 0 hz) hstair
  have hsecond := FPPred.eq (hentry 1 hz) hstair
  have hmerge := FPPred.eq (hentry 2 hz) ((hentry 0 (hl 0)).add (hentry 1 (hl 1)))
  have hconst := FPPred.eq (hentry 2 (hl 2)) hz
  have hcoords := FPPred.forall_lt hn (hfirst.and (hsecond.and (hmerge.and hconst)))
  have hout := FPPred.eq (hs 2) (UnaryFn.const negative.toNat)
  have hin := FPPred.eq hsgn₂ (xor_signs_unary (hs 0) (hs 1))
  refine ((FPPred.eq hsgn₀ hz).and
    ((FPPred.eq hsgn₁ hz).and (hin.and (hout.and hcoords)))).of_iff ?_
  intro z
  simp only [DividedTraceJunctions, Function.comp_apply, pairFst_pair, pairSnd_pair,
    List.length_replicate]

/-- Valid checkpoint traces on the two factors and the desired coefficient. -/
def DividedSignedChecked (negative : Bool) (z bits : List Bool) : Prop :=
  DividedPhaseChecked 0 z (dividedPayload 0 z bits) ∧
    DividedPhaseChecked 1 z (dividedPayload 1 z bits) ∧
      DividedPhaseChecked 2 z (dividedPayload 2 z bits) ∧ DividedTraceJunctions negative z bits

/-- The three phases and their junctions are jointly polynomial-time checkable. -/
theorem dividedSignedChecked_fp (negative : Bool) {Z Bits : List Bool → List Bool}
    (hZ : Z ∈ FP) (hbits : Bits ∈ FP) :
    FPPred (fun z => DividedSignedChecked negative (Z z) (Bits z)) := by
  have hh (word : Fin 3) := dividedPhaseChecked_fp word hZ (dividedPayload_mem_FP word hZ hbits)
  exact (hh 0).and ((hh 1).and ((hh 2).and (dividedTraceJunctions_fp negative hZ hbits)))

end Sandwich
