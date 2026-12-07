import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignSummaryFlagCorrect
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.PowerLayout

/-! # Correctness of the modular sign concatenation circuit -/

namespace RelativizedClasses

open PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private abbrev flagOutput {q : ℕ} (a b : SignSummary (Word q)) :=
  signSummaryFlagSchedule.circuit.eval (carryInputs (signSummaryField a) (signSummaryField b))

private theorem flagOutput_fields {q : ℕ} (a b : SignSummary (Word q)) :
    (∀ i : Fin 3, flagOutput a b (i.castLE (by decide)) = signSummaryField (a * b) i) ∧
      a.count + b.count + (↑(flagOutput a b 3).toNat : Word q) = (a * b).count := by
  have flags := signSummaryFlagSchedule_eval (carryInputs (signSummaryField a) (signSummaryField b))
  constructor
  · intro i
    fin_cases i
    · change flagOutput a b 0 = _
      rw [flagOutput, flags.1]
      cases a <;> cases b <;> rfl
    · change flagOutput a b 1 = _
      rw [flagOutput, flags.2.1]
      cases a <;> cases b <;> rfl
    · change flagOutput a b 2 = _
      rw [flagOutput, flags.2.2.1]
      cases a <;> cases b <;> rfl
  · cases a <;> cases b <;>
      simp [flagOutput, flags.2.2.2, carryInputs, signSummaryField, HMul.hMul, Mul.mul,
        SignSummary.append, SignSummary.count, Bool.toNat, add_assoc, add_left_comm, add_comm]

private theorem sumFrame_run {q : ℕ} (a b : SignSummary (Word q)) :
    let F := signSummarySumFrame q
    let A := carryAdderSchedule q
    let input := carryInputs (signSummaryBits a) (signSummaryBits b)
    (∀ i : Fin (2 ^ q), F.contents input F.depth i.val = modularBit (a.count + b.count) i) ∧
      ∀ j : Fin 4, F.contents input F.depth (A.width + j.val) = flagOutput a b j := by
  intro F A input
  let S := signSummaryFlagFrame q
  let C := signSummaryFlagSchedule
  obtain ⟨hflag, hcount⟩ := signSummaryFlagFrame_run a b
  have step := S.routeCarryAlong_contents A 4 (fun wire => .copy (C.width + wire))
    AddressedGate.copy input
  change F.contents input F.depth = _ at step
  rw [step, show (fun i : Fin (2 * 2 ^ q) =>
      (AddressedGate.copy (C.width + i.val)).eval (S.contents input S.depth)) =
      carryInputs (modularBit a.count) (modularBit b.count) from funext hcount,
    show (fun i : Fin 4 => (AddressedGate.copy i.val).eval (S.contents input S.depth)) =
      flagOutput a b from funext hflag]
  constructor
  · intro i
    rw [A.carryAlong_core _ _ (i.isLt.trans_le A.resultCount_le), ← A.eval_eq_contents]
    exact carryAdder_modularBit a.count b.count i
  · intro j
    exact A.carryAlong_retained _ _ le_rfl j

private theorem crossingFrame_run {q : ℕ} (a b : SignSummary (Word q)) :
    let F := signSummaryCrossingFrame q
    let A := carryAdderSchedule q
    let input := carryInputs (signSummaryBits a) (signSummaryBits b)
    (∀ i : Fin (2 ^ q), F.contents input F.depth i.val = modularBit (a * b).count i) ∧
      ∀ j : Fin 3, F.contents input F.depth (A.width + j.val) = signSummaryField (a * b) j := by
  intro F A input
  let S := signSummarySumFrame q
  let n := 2 ^ q
  let cross := flagOutput a b 3
  obtain ⟨hcount, hflag⟩ := sumFrame_run a b
  obtain ⟨hfields, hsum⟩ := flagOutput_fields a b
  have hop : (fun i : Fin (2 * n) => (signSummaryCrossingOperand q i.val).eval
      (S.contents input S.depth)) = carryInputs (modularBit (a.count + b.count))
        (modularBit (cross.toNat : Word q)) := by
    funext i
    have hi : i.val < 2 * n := i.isLt
    by_cases h : i.val < 2 ^ q
    · rw [signSummaryCrossingOperand, ite_eq_left h, AddressedGate.eval, carryInputs,
      dite_eq_left h]
      exact hcount ⟨i.val, h⟩
    · rw [signSummaryCrossingOperand, ite_eq_right h, carryInputs, dite_eq_right h]
      have hs : modularBit (cross.toNat : Word q) ⟨i.val - n, by omega⟩ =
          (decide (i.val = n) && cross) := by
        cases hc : cross
        · simp [modularBit, Bool.toNat]
        · rw [Bool.toNat_true, Nat.cast_one, modularBit_one]
          have hz : i.val - n = 0 ↔ i.val = n := by
            change i.val - 2 ^ q = 0 ↔ i.val = 2 ^ q
            omega
          simp only [Bool.and_true, hz]
      rw [hs]
      by_cases he : i.val = n
      · rw [ite_eq_left he, AddressedGate.eval, decide_eq_true he, Bool.true_and]
        exact hflag 3
      · rw [ite_eq_right he, AddressedGate.eval, decide_eq_false he, Bool.false_and]
  have step := S.routeCarryAlong_contents A 3 (signSummaryCrossingOperand q)
    (fun wire => .copy (A.width + wire)) input
  change F.contents input F.depth = _ at step
  rw [step, hop, show (fun i : Fin 3 => (AddressedGate.copy (A.width + i.val)).eval
      (S.contents input S.depth)) = signSummaryField (a * b) from
        funext (fun i => (hflag (i.castLE (by decide))).trans (hfields i))]
  constructor
  · intro i
    rw [A.carryAlong_core _ _ (i.isLt.trans_le A.resultCount_le), ← A.eval_eq_contents,
      carryAdder_modularBit]
    exact congrArg (fun word => modularBit word i) hsum
  · intro j
    exact A.carryAlong_retained _ _ le_rfl j

/-- One append step agrees with multiplication in the sign-summary monoid. -/
theorem signSummaryAppendSchedule_eval {q : ℕ} (a b : SignSummary (Word q)) (i : Fin (2 ^ q + 3)) :
    (signSummaryAppendSchedule q).circuit.eval (carryInputs (signSummaryBits a)
      (signSummaryBits b)) i =
      signSummaryBits (a * b) i := by
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents]
  obtain ⟨hc, hf⟩ := crossingFrame_run a b
  simp only [signSummaryOutputRoute, AddressedGate.eval, signSummaryBits]
  by_cases h : i.val < 2 ^ q
  · rw [ite_eq_left h, dite_eq_left h]
    exact hc ⟨i.val, h⟩
  · rw [ite_eq_right h, dite_eq_right h]
    exact hf ⟨i.val - 2 ^ q, by have h' := i.isLt; omega⟩

end RelativizedClasses
