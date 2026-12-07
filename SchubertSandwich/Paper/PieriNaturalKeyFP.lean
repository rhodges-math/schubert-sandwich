import SchubertSandwich.Paper.PieriNatural

/-! # Polynomial-time Pieri position keys and ranks

All scan-block arithmetic is unary polynomial-time arithmetic. Prefix counting and first-index
search use fixed polynomial bounds, so position queries have one uniform FP implementation.
-/

namespace Sandwich

open Complexity Encodings LinearProgramming

private theorem endpointAt_unary {L : List Bool → ℕ → ℕ} {Z : List Bool → List Bool}
    {I : List Bool → ℕ} (hL : UnaryFn (fun wire => L (pairFst wire) (pairSnd wire).length))
    (hZ : Z ∈ FP) (hI : UnaryFn I) : UnaryFn (fun z => L (Z z) (I z)) := by
  refine (hL.comp (mem_FP_pair hZ hI.mem_FP)).of_eq fun z => ?_
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

/-- The exact paper rank is computed in unary in polynomial time. -/
theorem pieriRank_unary {M : List Bool → ℕ} (hM : UnaryFn M) :
    UnaryFn (fun z => pieriRank (M z)) :=
  (((UnaryFn.const 6).mul ((UnaryFn.const 2).mul hM)).add
    ((UnaryFn.const 3).mul hM)).add (UnaryFn.const 1)

/-- Both components of the position key are uniform polynomial-time unary quantities. -/
theorem pieriNaturalKeyParts_unary {M I : List Bool → ℕ} {L R : List Bool → ℕ → ℕ}
    (hM : UnaryFn M) (hL : UnaryFn (fun wire => L (pairFst wire) (pairSnd wire).length))
    (hR : UnaryFn (fun wire => R (pairFst wire) (pairSnd wire).length)) (hI : UnaryFn I) :
    UnaryFn (fun z => (pieriNaturalKeyParts (M z) (L z) (R z) (I z)).1) ∧
      UnaryFn (fun z => (pieriNaturalKeyParts (M z) (L z) (R z) (I z)).2) := by
  have hd := (UnaryFn.const 3).mul ((UnaryFn.const 2).mul hM)
  have hfour := (UnaryFn.const 4).mul hM
  have hend := (hd.add (UnaryFn.const 1)).add ((UnaryFn.const 3).mul hM)
  have hjob := hI.div (UnaryFn.const 3)
  have htag := hI.mod (UnaryFn.const 3)
  have hleft := endpointAt_unary hL id_mem_FP hjob
  have hright := endpointAt_unary hR id_mem_FP hjob
  have hsiteIndex := hI.sub (hd.add (UnaryFn.const 1))
  have hsite := hsiteIndex.div (UnaryFn.const 3)
  have hsiteTag := hsiteIndex.mod (UnaryFn.const 3)
  have hmarked := UnaryFn.ite (FPPred.eq htag (UnaryFn.const 0))
    ((UnaryFn.const 4).mul hleft)
    (UnaryFn.ite (FPPred.eq htag (UnaryFn.const 2))
      (((UnaryFn.const 4).mul hright).add (UnaryFn.const 2)) hfour)
  have hsiteBlock := UnaryFn.ite (FPPred.eq hsiteTag (UnaryFn.const 2))
    (((UnaryFn.const 4).mul hsite).add (UnaryFn.const 3))
    (((UnaryFn.const 4).mul hsite).add (UnaryFn.const 1))
  have hblock := UnaryFn.ite (FPPred.lt hI hd) hmarked
    (UnaryFn.ite (FPPred.eq hI hd) (hfour.add (UnaryFn.const 2))
      (UnaryFn.ite (FPPred.lt hI hend) hsiteBlock (hfour.add (UnaryFn.const 1))))
  have hoffset := UnaryFn.ite (FPPred.lt hI hd) hjob
    (UnaryFn.ite (FPPred.eq hI hd) (UnaryFn.const 0)
      (UnaryFn.ite (FPPred.lt hI hend)
        (UnaryFn.ite (FPPred.eq hsiteTag (UnaryFn.const 2)) (UnaryFn.const 0) hsiteTag)
        (hI.sub hend)))
  constructor
  · refine hblock.of_eq fun z => ?_
    dsimp only [pieriNaturalKeyParts]
    split_ifs <;> rfl
  · refine hoffset.of_eq fun z => ?_
    dsimp only [pieriNaturalKeyParts]
    split_ifs <;> rfl

/-- The numerical position key is computed in unary without any validity premise. -/
theorem pieriNaturalKey_unary {M I : List Bool → ℕ} {L R : List Bool → ℕ → ℕ}
    (hM : UnaryFn M) (hL : UnaryFn (fun wire => L (pairFst wire) (pairSnd wire).length))
    (hR : UnaryFn (fun wire => R (pairFst wire) (pairSnd wire).length)) (hI : UnaryFn I) :
    UnaryFn (fun z => pieriNaturalKey (M z) (L z) (R z) (I z)) := by
  obtain ⟨hblock, hoffset⟩ := pieriNaturalKeyParts_unary hM hL hR hI
  exact (hblock.mul (((UnaryFn.const 3).mul ((UnaryFn.const 2).mul hM)).add
    (UnaryFn.const 3))).add hoffset

/-- The bounded scan range for position keys is unary polynomial-time. -/
theorem pieriKeyBound_unary {M : List Bool → ℕ} (hM : UnaryFn M) :
    UnaryFn (fun z => pieriKeyBound (M z)) :=
  (((UnaryFn.const 4).mul hM).add (UnaryFn.const 3)).mul
    (((UnaryFn.const 3).mul ((UnaryFn.const 2).mul hM)).add (UnaryFn.const 3))

private theorem endpointFst_unary {L : List Bool → ℕ → ℕ}
    (hL : UnaryFn (fun wire => L (pairFst wire) (pairSnd wire).length)) :
    UnaryFn (fun wire => L (pairFst (pairFst wire)) (pairSnd wire).length) := by
  refine (hL.comp (mem_FP_pair (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
    pairSnd_mem_FP)).of_eq fun wire => ?_
  simp only [pairFst_pair, pairSnd_pair, Function.comp_apply]

/-- The prefix rank of a key is computed by counting a polynomial number of eligible events. -/
theorem pieriNaturalPrefix_unary {M T : List Bool → ℕ} {L R : List Bool → ℕ → ℕ}
    (hM : UnaryFn M) (hL : UnaryFn (fun wire => L (pairFst wire) (pairSnd wire).length))
    (hR : UnaryFn (fun wire => R (pairFst wire) (pairSnd wire).length)) (hT : UnaryFn T) :
    UnaryFn (fun z => pieriNaturalPrefix (M z) (L z) (R z) (T z)) := by
  have hkey := pieriNaturalKey_unary
    (L := fun wire i => L (pairFst wire) i) (R := fun wire i => R (pairFst wire) i)
    (hM.comp pairFst_mem_FP)
    (endpointFst_unary hL) (endpointFst_unary hR) UnaryFn.idx
  refine ((pieriRank_unary hM).count (FPPred.lt hkey (hT.comp pairFst_mem_FP))).of_eq ?_
  intro z
  simp only [pieriNaturalPrefix, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- Every requested row has a total bounded polynomial-time first-key search. -/
theorem pieriNaturalKeyAt_unary {M I : List Bool → ℕ} {L R : List Bool → ℕ → ℕ}
    (hM : UnaryFn M) (hL : UnaryFn (fun wire => L (pairFst wire) (pairSnd wire).length))
    (hR : UnaryFn (fun wire => R (pairFst wire) (pairSnd wire).length)) (hI : UnaryFn I) :
    UnaryFn (fun z => pieriNaturalKeyAt (M z) (L z) (R z) (I z)) := by
  have hpref := pieriNaturalPrefix_unary
    (L := fun wire i => L (pairFst wire) i) (R := fun wire i => R (pairFst wire) i)
    (hM.comp pairFst_mem_FP)
    (endpointFst_unary hL) (endpointFst_unary hR) (UnaryFn.idx.add (UnaryFn.const 1))
  apply UnaryFn.firstIdx_of_iff (pieriKeyBound_unary hM) (FPPred.lt (hI.comp pairFst_mem_FP) hpref)
  intro z key _
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

/-- The initial-value decoder for a key is uniform unary polynomial time. -/
theorem pieriKeyValue_unary {M B O : List Bool → ℕ}
    (hM : UnaryFn M) (hB : UnaryFn B) (hO : UnaryFn O) :
    UnaryFn (fun z => pieriKeyValue (M z) (B z, O z)) := by
  have hd := (UnaryFn.const 3).mul ((UnaryFn.const 2).mul hM)
  have hbase := hd.add (UnaryFn.const 1)
  have hfour := (UnaryFn.const 4).mul hM
  have hvalue := (UnaryFn.const 3).mul hO
  have hsite := hbase.add ((UnaryFn.const 3).mul (hB.div (UnaryFn.const 4)))
  have hphase := hB.mod (UnaryFn.const 4)
  have hinside := UnaryFn.ite (FPPred.eq hphase (UnaryFn.const 0)) hvalue
    (UnaryFn.ite (FPPred.eq hphase (UnaryFn.const 1)) (hsite.add hO)
      (UnaryFn.ite (FPPred.eq hphase (UnaryFn.const 2)) (hvalue.add (UnaryFn.const 2))
        (hsite.add (UnaryFn.const 2))))
  have houtside := UnaryFn.ite (FPPred.eq hB hfour) (hvalue.add (UnaryFn.const 1))
    (UnaryFn.ite (FPPred.eq hB (hfour.add (UnaryFn.const 1)))
      ((hbase.add ((UnaryFn.const 3).mul hM)).add hO) hd)
  refine (UnaryFn.ite (FPPred.lt hB hfour) hinside houtside).of_eq fun z => ?_
  dsimp only [pieriKeyValue]
  have hmod : B z % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize hphase : B z % 4 = phase at *
  interval_cases phase <;> rfl

/-- Reading the initial permutation uses one bounded key search and the value decoder. -/
theorem pieriNaturalInitial_unary {M I : List Bool → ℕ} {L R : List Bool → ℕ → ℕ}
    (hM : UnaryFn M) (hL : UnaryFn (fun wire => L (pairFst wire) (pairSnd wire).length))
    (hR : UnaryFn (fun wire => R (pairFst wire) (pairSnd wire).length)) (hI : UnaryFn I) :
    UnaryFn (fun z => pieriNaturalInitial (M z) (L z) (R z) (I z)) := by
  have hkey := pieriNaturalKeyAt_unary hM hL hR hI
  have hbase := ((UnaryFn.const 3).mul ((UnaryFn.const 2).mul hM)).add (UnaryFn.const 3)
  exact pieriKeyValue_unary hM (hkey.div hbase) (hkey.mod hbase)

/-- Advancing a marked value along the prescribed target cycle is unary polynomial time. -/
theorem pieriNaturalTargetValue_unary {M V : List Bool → ℕ} (hM : UnaryFn M) (hV : UnaryFn V) :
    UnaryFn (fun z => pieriNaturalTargetValue (M z) (V z)) :=
  UnaryFn.ite (FPPred.lt hV ((UnaryFn.const 3).mul ((UnaryFn.const 2).mul hM)))
    (UnaryFn.ite (FPPred.eq (hV.mod (UnaryFn.const 3)) (UnaryFn.const 2))
      (hV.sub (UnaryFn.const 1)) (hV.add (UnaryFn.const 2)))
    (UnaryFn.ite (FPPred.eq hV ((UnaryFn.const 3).mul ((UnaryFn.const 2).mul hM)))
      (UnaryFn.const 0) hV)

/-- Reading the target permutation is uniform unary polynomial time. -/
theorem pieriNaturalTarget_unary {M I : List Bool → ℕ} {L R : List Bool → ℕ → ℕ}
    (hM : UnaryFn M) (hL : UnaryFn (fun wire => L (pairFst wire) (pairSnd wire).length))
    (hR : UnaryFn (fun wire => R (pairFst wire) (pairSnd wire).length)) (hI : UnaryFn I) :
    UnaryFn (fun z => pieriNaturalTarget (M z) (L z) (R z) (I z)) :=
  pieriNaturalTargetValue_unary hM (pieriNaturalInitial_unary hM hL hR hI)

/-- Every site or appended cut is a bounded prefix count of its marked dummy key. -/
theorem pieriNaturalCut_unary {M I : List Bool → ℕ} {L R : List Bool → ℕ → ℕ}
    (hM : UnaryFn M) (hL : UnaryFn (fun wire => L (pairFst wire) (pairSnd wire).length))
    (hR : UnaryFn (fun wire => R (pairFst wire) (pairSnd wire).length)) (hI : UnaryFn I) :
    UnaryFn (fun z => pieriNaturalCut (M z) (L z) (R z) (I z)) := by
  have hbase := ((UnaryFn.const 3).mul ((UnaryFn.const 2).mul hM)).add (UnaryFn.const 3)
  have hsite := ((((UnaryFn.const 4).mul hI).add (UnaryFn.const 1)).mul hbase).add
    (UnaryFn.const 1)
  have htail := (((((UnaryFn.const 4).mul hM).add (UnaryFn.const 1)).mul hbase).add
    ((UnaryFn.const 3).mul (hI.sub hM))).add (UnaryFn.const 1)
  exact pieriNaturalPrefix_unary hM hL hR (UnaryFn.ite (FPPred.lt hI hM) hsite htail)

/-- Searching the separated factors at a position uses one bounded unary first-index query. -/
theorem pieriNaturalFactorAt_unary {M I : List Bool → ℕ} {L R : List Bool → ℕ → ℕ}
    (hM : UnaryFn M) (hL : UnaryFn (fun wire => L (pairFst wire) (pairSnd wire).length))
    (hR : UnaryFn (fun wire => R (pairFst wire) (pairSnd wire).length)) (hI : UnaryFn I) :
    UnaryFn (fun z => pieriNaturalFactorAt (M z) (L z) (R z) (I z)) := by
  have hcut := pieriNaturalCut_unary
    (L := fun wire i => L (pairFst wire) i) (R := fun wire i => R (pairFst wire) i)
    (hM.comp pairFst_mem_FP) (endpointFst_unary hL) (endpointFst_unary hR) UnaryFn.idx
  have hrow := hI.comp pairFst_mem_FP
  have htest := (FPPred.eq (hrow.add (UnaryFn.const 1)) hcut).or
    ((FPPred.eq hrow hcut).or (FPPred.eq hrow (hcut.add (UnaryFn.const 1))))
  apply UnaryFn.firstIdx_of_iff (hM.add ((UnaryFn.const 2).mul hM)) htest
  intro z index _
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

/-- Reading the column-factor permutation is uniform unary polynomial time on all inputs. -/
theorem pieriNaturalColumn_unary {M I : List Bool → ℕ} {L R : List Bool → ℕ → ℕ}
    (hM : UnaryFn M) (hL : UnaryFn (fun wire => L (pairFst wire) (pairSnd wire).length))
    (hR : UnaryFn (fun wire => R (pairFst wire) (pairSnd wire).length)) (hI : UnaryFn I) :
    UnaryFn (fun z => pieriNaturalColumn (M z) (L z) (R z) (I z)) := by
  have hindex := pieriNaturalFactorAt_unary hM hL hR hI
  have hcut := pieriNaturalCut_unary hM hL hR hindex
  exact UnaryFn.ite (FPPred.lt hindex (hM.add ((UnaryFn.const 2).mul hM)))
    (UnaryFn.ite (FPPred.eq hI (hcut.add (UnaryFn.const 1)))
      (hI.sub (UnaryFn.const 2)) (hI.add (UnaryFn.const 1))) hI

end Sandwich
