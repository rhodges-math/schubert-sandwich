import SchubertSandwich.RelativizedClasses.CircuitIteration.TransitionFields
import SchubertSandwich.RelativizedClasses.CircuitIteration.TransitionOutputs

/-! # In polynomial time, select all the signed clauses of the successor -/

namespace RelativizedClasses.CircuitIteration

open Complexity

private theorem boolConst_fp (b : Bool) : FPPred (fun _ => b = true) :=
  FPPred.const _

private theorem falseInputBit : InputBitFn (fun _ => .value false) :=
  InputBitFn.value (boolConst_fp false)

private theorem trueInputBit : InputBitFn (fun _ => .value true) :=
  InputBitFn.value (boolConst_fp true)

private def clipTape (k t : ℕ) : Fin (k + 2) :=
  ⟨min t (k + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem clipTape_val {k t : ℕ} (h : t < k + 2) :
    (clipTape k t).val = t :=
  min_eq_left (by omega)

private theorem clippedTape_unary (k : ℕ) {T : List Bool → ℕ} (hT : UnaryFn T) :
    UnaryFn (fun x => (clipTape k (T x)).val) :=
  hT.min (UnaryFn.const (k + 1))

/-- A row match is a polynomial-time choice of signed input bit. -/
theorem guardLiteral_effective {k : ℕ} (M : TM k)
    {W R S : List Bool → ℕ} (hW : UnaryFn W) (hR : UnaryFn R) (hS : UnaryFn S)
    (hpos : ∀ x, 0 < W x) :
    InputBitFn (fun x => guardLiteral M (W x) (R x) (S x)) := by
  let c := UnaryFn.const
  let t (x : List Bool) := (S x - 1) / 3
  let b (x : List Bool) := (S x - 1) % 3
  let ti (x : List Bool) := clipTape k (t x)
  let bi (x : List Bool) : Fin 2 := ⟨b x - 1, by
    have hb : b x < 3 := Nat.mod_lt _ (by decide)
    omega⟩
  have ht := (hS.sub (c 1)).div (c 3)
  have hb := (hS.sub (c 1)).mod (c 3)
  have hti := clippedTape_unary k ht
  have hi := candidateControl_unary (k := k) hW hR
  have hh := candidateHead_unary hW hR hpos hti
  have hwire := cellWire_unary (Fintype.card M.Q) hW hti hh hb
  have hstate := controlTuple_field_unary M (fun r => (M.stateEquiv r.1).val) hi
  have hstateLit := InputBitFn.literal (boolConst_fp false) ((c 1).add hstate)
  have hkey := controlTuple_tape_field_unary M (fun r t => symbolKey (r.2 t)) hi hti
  have hsign : FPPred (fun x => (!tapeSymbolBit ((candidateRead M (W x) (R x)).2 (ti x))
      (bi x)) = true) := by
    refine (keyBit_fpPred hkey (hb.sub (c 1))).not.of_iff fun x => ?_
    rw [← keyBit_eq]
    change ¬keyBit (symbolKey ((candidateRead M (W x) (R x)).2 (ti x))) (bi x).val = true ↔
      (!keyBit (symbolKey ((candidateRead M (W x) (R x)).2 (ti x))) (bi x).val) = true
    simp
  have hsym := InputBitFn.literal hsign hwire
  have hhead := InputBitFn.literal (boolConst_fp false) hwire
  refine (InputBitFn.ite (FPPred.eq hS (c 0)) hstateLit
    (InputBitFn.ite (FPPred.lt ht (c (k + 2)))
      (InputBitFn.ite (FPPred.eq hb (c 0)) hhead hsym) falseInputBit)).of_eq ?_
  · intro x
    by_cases hs : S x = 0
    · simp [guardLiteral, hs, controlWire, candidateRead]
    · by_cases htx : t x < k + 2
      · have htval := clipTape_val htx
        have htfin : ti x = ⟨t x, htx⟩ := Fin.ext htval
        by_cases hbx : b x = 0
        · simp [guardLiteral, hs, htx, htval, hbx, t, b]
        · simp [guardLiteral, hs, htx, htfin, hbx, t, b, ti, bi]
      · simp [guardLiteral, hs, htx, t]

private theorem symbolLiteral_effective {k : ℕ} (M : TM k)
    {W R C : List Bool → ℕ} {T : List Bool → Fin (k + 2)} {B : List Bool → Fin 2}
    (hW : UnaryFn W) (hR : UnaryFn R) (hC : UnaryFn C)
    (hT : UnaryFn (fun x => (T x).val)) (hB : UnaryFn (fun x => (B x).val))
    (hpos : ∀ x, 0 < W x) (negative : Bool) :
    InputBitFn (fun x => symbolLiteral M (W x) (R x) (T x) (C x) (B x) negative) := by
  let c := UnaryFn.const
  have hI := candidateControl_unary (k := k) hW hR
  have hkey : UnaryFn (fun x => writeKey ((candidateRule M (W x) (R x)).write (T x))) :=
    controlTuple_tape_field_unary M (fun r t => writeKey ((windowRule M r).write t)) hI hT
  have hhead := candidateHead_unary hW hR hpos hT
  have haddr := cellWire_unary (Fintype.card M.Q) hW hT hC (hB.add (c 1))
  have hsame := (FPPred.eq hC hhead).and (FPPred.eq hhead (c 0)).not
  have hwrite := FPPred.lt hkey (c 4)
  have hIsBit := keyBit_fpPred hkey hB
  have hvalue : FPPred (fun x =>
      xor (keyBit (writeKey ((candidateRule M (W x) (R x)).write (T x))) (B x).val) negative =
        true) := by
    cases negative
    · exact hIsBit.of_iff fun _ => by simp
    · exact hIsBit.not.of_iff fun _ => by simp
  refine (InputBitFn.ite (hsame.and hwrite) (InputBitFn.value hvalue)
    (InputBitFn.literal (boolConst_fp negative) haddr)).of_eq ?_
  intro x
  unfold symbolLiteral WindowRule.replacement
  dsimp only
  by_cases hx : C x = candidateHead k (W x) (R x) (T x).val ∧
      candidateHead k (W x) (R x) (T x).val ≠ 0
  · cases hg : (candidateRule M (W x) (R x)).write (T x) with
    | none => simp [hx, writeKey]
    | some g =>
      have hs : symbolKey g < 4 := by cases g <;> decide
      simp [hx, hs, writeKey, keyBit_eq]
  · simp [hx]

/-- A selected row's write is a polynomial-time choice of signed input bit or constant. -/
theorem outputLiteral_effective {k : ℕ} (M : TM k)
    {W P R S : List Bool → ℕ}
    (hW : UnaryFn W) (hP : UnaryFn P) (hR : UnaryFn R) (hS : UnaryFn S)
    (hpos : ∀ x, 0 < W x) :
    InputBitFn (fun x => outputLiteral M (W x) (P x) (R x) (S x)) := by
  let n := Fintype.card M.Q
  let c := UnaryFn.const
  let a (x : List Bool) := P x - (1 + n)
  let t (x : List Bool) := ((a x) / 3) / W x
  let p (x : List Bool) := ((a x) / 3) % W x
  let b (x : List Bool) := (a x) % 3
  let ti (x : List Bool) := clipTape k (t x)
  let bi (x : List Bool) : Fin 2 := ⟨b x - 1, by
    have : b x < 3 := Nat.mod_lt _ (by decide)
    omega⟩
  have hI := candidateControl_unary (k := k) hW hR
  have hcontrol : UnaryFn (fun x => (M.stateEquiv (candidateRule M (W x) (R x)).control).val) :=
    controlTuple_field_unary M (fun r => (M.stateEquiv (windowRule M r).control).val) hI
  have hhalt := FPPred.eq hcontrol (c (M.stateEquiv M.qhalt).val)
  have hleft := symbolLiteral_effective M (T := fun _ => outputTapeIndex k) (B := fun _ => 0)
    hW hR (c 1) (c (outputTapeIndex k).val) (c 0) hpos true
  have hright := symbolLiteral_effective M (T := fun _ => outputTapeIndex k) (B := fun _ => 1)
    hW hR (c 1) (c (outputTapeIndex k).val) (c 1) hpos false
  have hv := InputBitFn.ite (hhalt.and (FPPred.lt (c 1) hW))
    (InputBitFn.ite (FPPred.eq hS (c 0)) hleft hright) falseInputBit
  have hstate := InputBitFn.value
    (B := fun x => decide ((M.stateEquiv (candidateRule M (W x) (R x)).control).val = P x - 1))
    ((FPPred.eq hcontrol (hP.sub (c 1))).of_iff fun _ => decide_eq_true_iff.symm)
  have ha := hP.sub (c (1 + n))
  have ht := (ha.div (c 3)).div hW
  have hp := (ha.div (c 3)).mod hW
  have hb := ha.mod (c 3)
  have hti := clippedTape_unary k ht
  have hdir := controlTuple_tape_field_unary M
    (fun r t => directionKey ((windowRule M r).move t)) hI hti
  have hhead := candidateHead_unary hW hR hpos hti
  have hmove := moveAddress_unary hhead hdir
  have hmoved := InputBitFn.value (B := fun x => decide (moveAddress
    ((candidateRule M (W x) (R x)).move (ti x))
    (candidateHead k (W x) (R x) (ti x).val) = p x))
    ((FPPred.eq hmove hp).of_iff fun _ => decide_eq_true_iff.symm)
  have hsymbol := symbolLiteral_effective M (T := ti) (B := bi)
    hW hR hp hti (hb.sub (c 1)) hpos false
  have hcell := InputBitFn.ite (FPPred.lt ht (c (k + 2)))
    (InputBitFn.ite (FPPred.eq hb (c 0)) hmoved hsymbol) falseInputBit
  have hnormal := InputBitFn.ite (FPPred.eq hS (c 0))
    (InputBitFn.ite (FPPred.lt hP (c (1 + n))) hstate hcell) trueInputBit
  refine (InputBitFn.ite (FPPred.eq hP (c 0)) hv hnormal).of_eq ?_
  intro x
  by_cases hpx : P x = 0
  · have hEq :
        (M.stateEquiv (candidateRule M (W x) (R x)).control).val =
          (M.stateEquiv M.qhalt).val ↔ (candidateRule M (W x) (R x)).control = M.qhalt := by
      rw [← Fin.ext_iff, Equiv.apply_eq_iff_eq]
    by_cases hvx : (candidateRule M (W x) (R x)).control = M.qhalt ∧ 1 < W x <;>
      simp [outputLiteral, hpx, hEq, hvx]
  · by_cases hs : S x = 0
    · by_cases hq : P x < 1 + n
      · simp [outputLiteral, hpx, hs, hq, n, candidateRule, candidateRead]
      · by_cases ht' : t x < k + 2
        · have htv := clipTape_val ht'
          have htf : ti x = ⟨t x, ht'⟩ := Fin.ext htv
          by_cases hb' : b x = 0 <;>
            simp [outputLiteral, hpx, hs, hq, ht', htf, hb', n, t, a, b, p, ti, bi,
              candidateRule, candidateRead]
          rfl
        · simp [outputLiteral, hpx, hs, hq, ht', t, a, n]
    · simp [outputLiteral, hpx, hs]

end RelativizedClasses.CircuitIteration
