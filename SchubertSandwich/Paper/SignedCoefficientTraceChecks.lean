import SchubertSandwich.Paper.SignedCoefficientTraceWire

/-! # Polynomial-time local checks of divided-difference checkpoints -/

namespace Sandwich

open Complexity Encodings

private theorem xor_nat_unary {A B S : List Bool → ℕ}
    (ha : UnaryFn A) (hb : UnaryFn B) (hs : UnaryFn S) :
    UnaryFn (fun z => (Bool.xor (decide (S z = 1)) (decide (A z < B z))).toNat) := by
  let signed := UnaryFn.ite (FPPred.eq hs (UnaryFn.const 1)) (UnaryFn.const 1) (UnaryFn.const 0)
  refine (UnaryFn.ite (FPPred.lt ha hb) ((UnaryFn.const 1).sub signed) signed).of_eq fun z => ?_
  by_cases ht : A z < B z <;> by_cases h₁ : S z = 1 <;> simp [ht, h₁]

/-- The sign and all exponent transitions in one row are checkable in polynomial time. -/
theorem dividedPhaseStep_fp {N P J : List Bool → ℕ} {Bits : List Bool → List Bool}
    (hn : UnaryFn N) (hp : UnaryFn P) (hj : UnaryFn J) (hbits : Bits ∈ FP) :
    FPPred (fun z => DividedPhaseStepCheck (N z) (P z) (J z) (Bits z)) := by
  have hz := UnaryFn.const 0
  have hone := UnaryFn.const 1
  have htwo := UnaryFn.const 2
  have hnext := hj.add hone
  have hright := hp.add hone
  have ha := dividedPhaseCell_unary hn hbits hj (hp.add htwo)
  have hb := dividedPhaseCell_unary hn hbits hj (hright.add htwo)
  have hk := dividedPhaseCell_unary hn hbits hj hz
  have hs := dividedPhaseCell_unary hn hbits hj hone
  have hs' := dividedPhaseCell_unary hn hbits hnext hone
  have hval := FPPred.lt hk (UnaryFn.ite (FPPred.lt hb ha) (ha.sub hb) (hb.sub ha))
  have hsign := FPPred.eq hs' (xor_nat_unary ha hb hs)
  have hi := UnaryFn.index.add htwo
  have hvec := dividedPhaseCell_unary (hn.comp pairFst_mem_FP)
    (mem_FP_comp pairFst_mem_FP hbits) (hj.comp pairFst_mem_FP) hi
  have hvec' := dividedPhaseCell_unary (hn.comp pairFst_mem_FP)
    (mem_FP_comp pairFst_mem_FP hbits) (hnext.comp pairFst_mem_FP) hi
  have hvg := FPPred.lt (hb.comp pairFst_mem_FP) (ha.comp pairFst_mem_FP)
  have hva := ha.comp pairFst_mem_FP
  have hvb := hb.comp pairFst_mem_FP
  have hvk := hk.comp pairFst_mem_FP
  have hnewRight := UnaryFn.ite hvg (hvb.add hvk) ((hvb.sub hone).sub hvk)
  have hnewLeft := UnaryFn.ite hvg ((hva.sub hone).sub hvk) (hva.add hvk)
  have hnew := UnaryFn.ite (FPPred.eq UnaryFn.index (hright.comp pairFst_mem_FP)) hnewRight
    (UnaryFn.ite (FPPred.eq UnaryFn.index (hp.comp pairFst_mem_FP)) hnewLeft hvec)
  refine (hval.and (hsign.and (FPPred.forall_lt hn (FPPred.eq hvec' hnew)))).of_iff ?_
  intro z
  simp only [DividedPhaseStepCheck, Function.comp_apply, pairFst_pair, pairSnd_pair,
    List.length_replicate]

private theorem phaseRowBounds_fp {N J : List Bool → ℕ} {Bits : List Bool → List Bool}
    (hn : UnaryFn N) (hj : UnaryFn J) (hbits : Bits ∈ FP) :
    FPPred (fun z => dividedPhaseCell (N z) (Bits z) (J z) 1 ≤ 1 ∧
      ∀ i < N z, dividedPhaseCell (N z) (Bits z) (J z) (i + 2) < dividedFieldLimit (N z)) := by
  have hs := dividedPhaseCell_unary hn hbits hj (UnaryFn.const 1)
  have hfield := dividedPhaseCell_unary (hn.comp pairFst_mem_FP)
    (mem_FP_comp pairFst_mem_FP hbits) (hj.comp pairFst_mem_FP)
    (UnaryFn.index.add (UnaryFn.const 2))
  have hlimit := (((UnaryFn.const 2).mul hn).add (UnaryFn.const 2)).comp pairFst_mem_FP
  refine ((FPPred.le hs (UnaryFn.const 1)).and (FPPred.forall_lt hn
    (FPPred.lt hfield hlimit))).of_iff ?_
  intro z
  simp only [dividedFieldLimit, Function.comp_apply, pairFst_pair, pairSnd_pair,
    List.length_replicate]

/-- Each phase's exact binary length is polynomial-time in unary. -/
theorem dividedPhaseBits_unary {N L : List Bool → ℕ} (hn : UnaryFn N) (hl : UnaryFn L) :
    UnaryFn (fun z => dividedPhaseBits (N z) (L z)) :=
  ((hl.add (UnaryFn.const 1)).mul (hn.add (UnaryFn.const 2))).mul (hn.add (UnaryFn.const 2))

/-- A phase with its exact field bounds and every transition is polynomial-time checkable. -/
theorem dividedPhaseChecked_fp (word : Fin 3) {Z Bits : List Bool → List Bool}
    (hz : Z ∈ FP) (hbits : Bits ∈ FP) :
    FPPred (fun z => DividedPhaseChecked word (Z z) (Bits z)) := by
  have hn := inputDimension_unary hz
  have hl := dividedWordLength_unary word hz
  have hsize := FPPred.eq (UnaryFn.length hbits) (dividedPhaseBits_unary hn hl)
  have hlast := FPPred.eq (dividedPhaseCell_unary hn hbits hl (UnaryFn.const 0)) (UnaryFn.const 0)
  have hn' := hn.comp pairFst_mem_FP
  have hbits' := mem_FP_comp pairFst_mem_FP hbits
  have hrows := FPPred.forall_lt (hl.add (UnaryFn.const 1))
    (phaseRowBounds_fp hn' UnaryFn.index hbits')
  have hchoice := dividedPhaseCell_unary hn' hbits' UnaryFn.index (UnaryFn.const 0)
  have hsizeChoice := ((UnaryFn.const 2).mul hn').add (UnaryFn.const 1)
  have hsteps := FPPred.forall_lt hl
    ((FPPred.lt hchoice hsizeChoice).and (dividedPhaseStep_fp hn'
      (dividedWordLabel_unary word (mem_FP_comp pairFst_mem_FP hz) UnaryFn.index)
      UnaryFn.index hbits'))
  refine (hsize.and (hlast.and (hrows.and hsteps))).of_iff ?_
  intro z
  simp only [DividedPhaseChecked, Function.comp_apply, pairFst_pair, pairSnd_pair,
    List.length_replicate]

end Sandwich
