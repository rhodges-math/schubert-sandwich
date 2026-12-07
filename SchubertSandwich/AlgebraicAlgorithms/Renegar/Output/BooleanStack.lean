import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.BooleanStackLoop
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.BooleanStackStepSpec
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.BooleanStackNode

/-! # Exact evaluation of the Boolean matrix using the prefix operand stack -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private theorem qeBooleanStackFormulaSize_pos {m : ℕ} (f : SignFormula m) : 0 < f.size := by
  cases f <;> simp [SignFormula.size]

private theorem qeBooleanStackRaw_fold {source : LayerSchedule} (packed : Fin source.literalCount
    → Bool)
    (input : RealQEFormula) (row : Fin input.atomCount → SignType)
    (h : QEBooleanStackNodeReads input row (source.contents packed source.depth))
    (r : ℕ) (hr : r ≤ input.formula.size) (stack : List Bool)
    (hFold : (input.formula.prefixInstructions.reverse.take r).foldl
      (SignInstruction.step fun i => sampleAtomSignValue (input.sign i) (row i)) (some [])
        = some stack)
    (slot : Fin (input.formula.size + 1)) :
    (qeBooleanStackRaw source input.formula.size).contents packed
      (qeBooleanStackBoundary source input.formula.size r) slot.val = stack.getD slot.val
        false := by
  let nodes := input.formula.size
  let W := qeBooleanStackStepSchedule (nodes + 1)
  let S := qeBooleanStackRaw source nodes
  let code := input.formula.prefixInstructions.reverse
  let values := fun i => sampleAtomSignValue (input.sign i) (row i)
  have hLen : code.length = nodes := by simp [code, nodes]
  induction r generalizing stack slot with
  | zero =>
    have hs : ([] : List Bool) = stack := Option.some.inj hFold
    subst stack
    exact qeBooleanStackBoundary_zero source nodes packed slot
  | succ r ih =>
    have hRound : r < nodes := Nat.lt_of_succ_le hr
    have hCode : r < code.length := by rwa [hLen]
    let node : Fin nodes := ⟨nodes - 1 - r, by omega⟩
    let inst := qeBooleanStackInstruction input.formula node
    let value := source.contents packed source.depth (node.val * 4 + 3)
    let prior := S.contents packed (qeBooleanStackBoundary source nodes r)
    let args := fun j : Fin W.literalCount => (qeBooleanStackRoundLoad nodes W.width r
      j.val).eval prior
    let saved := fun j : Fin source.width => prior (W.width + j.val)
    obtain ⟨prev, hPrev⟩ := input.formula.reversePrefix_stack_exists values r
    have hInst : code[r]'hCode = inst := by
      change input.formula.prefixInstructions.reverse[r]'hCode = _
      rw [List.getElem_reverse]
      have eq : input.formula.prefixInstructions.length - 1 - r = node.val := by
        simp only [SignFormula.prefixInstructions_length, node, nodes]
      simp only [eq]
      rfl
    have hStep : inst.step values (some prev) = some stack := by
      change (code.take (r + 1)).foldl (SignInstruction.step values) (some []) = some stack at hFold
      rw [List.take_succ_eq_append_getElem hCode, List.foldl_append, hPrev, List.foldl_cons,
        List.foldl_nil, hInst] at hFold
      exact hFold
    have hDepth : prev.length ≤ nodes := by
      have hb := input.formula.reversePrefix_stack_le values r
      rw [hPrev] at hb
      exact hb
    have hRead (v : Fin (nodes + 1)) : prior v.val = prev.getD v.val false := by
      exact ih hRound.le prev hPrev v
    have hArgs : args = qeBooleanStackStepBits (fun k => prev.getD k false) inst.node.1 value := by
      funext j
      have hj : j.val < (nodes + 1) + 4 := j.isLt
      by_cases hj₀ : j.val < nodes + 1
      · simp only [args, qeBooleanStackRoundLoad, qeBooleanStackStepBits, hj₀, ite_true,
        AddressedGate.eval]
        exact hRead ⟨j.val, hj₀⟩
      · simp only [args, qeBooleanStackRoundLoad, qeBooleanStackStepBits, hj₀, ite_false,
        AddressedGate.eval]
        have hSaved := qeBooleanStackRaw_metadata (source := source) (nodes := nodes) packed
          r hRound.le
          (node.val * 4 + (j.val - (nodes + 1)))
        change prior (W.width + (node.val * 4 + (j.val - (nodes + 1)))) = _ at hSaved
        change prior (W.width + (node.val * 4 + (j.val - (nodes + 1)))) =
          (if j.val < (nodes + 1) + 3 then inst.node.1.testBit (j.val - (nodes + 1)) else value)
        rw [hSaved]
        by_cases hTag : j.val < (nodes + 1) + 3
        · rw [ite_eq_left hTag]
          exact h.tag node ⟨j.val - (nodes + 1), by omega⟩
        · rw [ite_eq_right hTag, show j.val - (nodes + 1) = 3 by omega]
    have hValue (i : Fin input.atomCount) (he : inst = .read i) : value = values i :=
      h.atom node i he
    have hCap : 2 ≤ nodes + 1 := by have := qeBooleanStackFormulaSize_pos input.formula; omega
    calc
      _ = (W.carryAlong source.width).contents (W.carryInputs args saved) W.depth slot.val :=
        congrFun (qeBooleanStackRaw_round (nodes := nodes) hRound packed) slot.val
      _ = W.contents args W.depth slot.val :=
        W.carryAlong_core args saved (slot.isLt.trans_le W.resultCount_le)
      _ = _ := by
        rw [hArgs]
        exact qeBooleanStackStepSchedule_step hCap values inst value hValue prev stack
          (hDepth.trans (Nat.le_succ _)) hStep slot

/-- The backward stack run on decoded instructions returns the formula's Boolean value. -/
theorem qeBooleanStackFromNode_eval {source : LayerSchedule} (packed : Fin source.literalCount
    → Bool)
    (input : RealQEFormula) (row : Fin input.atomCount → SignType)
    (h : QEBooleanStackNodeReads input row (source.contents packed source.depth)) :
    (qeBooleanStackFromNode source input.formula.size).circuit.eval packed 0 =
      input.formula.eval (fun i => sampleAtomSignValue (input.sign i) (row i)) := by
  let nodes := input.formula.size
  let values := fun i => sampleAtomSignValue (input.sign i) (row i)
  let S := qeBooleanStackRaw source nodes
  have hFold := input.formula.reversePrefix_eval values []
  have hl : input.formula.prefixInstructions.reverse.length ≤ nodes := by simp [nodes]
  have hRun := qeBooleanStackRaw_fold packed input row h nodes le_rfl (input.formula.eval
    values :: [])
    (by rwa [List.take_of_length_le hl]) ⟨0, Nat.zero_lt_succ _⟩
  change S.contents packed S.depth 0 = _ at hRun
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents (i :=
    (0 : Fin 1))]
  exact hRun

/-- The complete Boolean evaluator starts from the original sign row and normalized metadata. -/
abbrev qeBooleanStackSchedule (source : LayerSchedule) (atoms nodes nodePower indexBits metadata
    signs : ℕ) :
    LayerSchedule :=
  qeBooleanStackFromNode (qeBooleanStackNodeFrame source atoms nodes nodePower indexBits
    metadata signs) nodes

/-- The full stack circuit evaluates the formula on the given signs and relation tags. -/
theorem qeBooleanStackSchedule_eval {source : LayerSchedule} {q metadata signs : ℕ}
    (packed : Fin source.literalCount → Bool) (input : RealQEFormula) (row : Fin input.atomCount
      → SignType)
    (h : QEBooleanStackReads input row (source.contents packed source.depth) metadata signs)
    (hCount : input.formula.size ≤ 2 ^ q) :
    (qeBooleanStackSchedule source input.atomCount input.formula.size q
      (input.atomCount.log2 + 1) metadata signs).circuit.eval packed 0 = input.formula.eval
        (fun i => sampleAtomSignValue (input.sign i) (row i)) := by
  let F := qeBooleanStackNodeFrame source input.atomCount input.formula.size q
    (input.atomCount.log2 + 1) metadata signs
  exact qeBooleanStackFromNode_eval (source := F) packed input row
    (qeBooleanStackNodeFrame_reads packed input row h hCount)

/-- Compose the instruction loader and the backward stack loop into one directory. -/
theorem qeBooleanStackSchedule_directory {source : List Bool → LayerSchedule} (hS : LayerDirectory
    source)
    {atoms nodes nodePower indexBits metadata signs : List Bool → ℕ}
    (ha : DirectoryNat atoms) (hn : DirectoryNat nodes) (hq : UnaryFn nodePower)
    (ht : UnaryFn indexBits) (hm : DirectoryNat metadata) (hs : DirectoryNat signs) :
    LayerDirectory (fun x => qeBooleanStackSchedule (source x) (atoms x) (nodes x) (nodePower x)
      (indexBits x) (metadata x) (signs x)) :=
  qeBooleanStackFromNode_directory (qeBooleanStackNodeFrame_directory hS ha hn hq ht hm hs) hn

/-- The full stack clock is affine in the operand index width and instruction count. -/
theorem qeBooleanStackSchedule_depth (source : LayerSchedule) (atoms nodes q t metadata signs : ℕ) :
    (qeBooleanStackSchedule source atoms nodes q t metadata signs).depth =
      source.depth + (2 * t + 10 * nodes + 16) := by
  rw [qeBooleanStackFromNode_depth]
  change (source.depth + (1 + 7) + (1 + 0) + (1 + t) + (1 + 0) + (1 + 0) + (1 + t) + (1 + 0)) +
    10 * nodes + 2 = _
  omega

/-- Compute unary stack depth from the source clock, instruction count and index width. -/
theorem qeBooleanStackSchedule_unaryDepth {source : List Bool → LayerSchedule}
    (hS : UnaryFn (fun x => (source x).depth)) {atoms nodes nodePower indexBits metadata signs
      : List Bool → ℕ}
    (hn : UnaryFn nodes) (ht : UnaryFn indexBits) :
    UnaryFn (fun x => (qeBooleanStackSchedule (source x) (atoms x) (nodes x) (nodePower x)
      (indexBits x) (metadata x) (signs x)).depth) :=
  (hS.add ((((UnaryFn.const 2).mul ht).add ((UnaryFn.const 10).mul hn)).add (.const 16))).of_eq
    (fun x => (qeBooleanStackSchedule_depth (source x) (atoms x) (nodes x) (nodePower x)
      (indexBits x)
      (metadata x) (signs x)).symm)

end RelativizedClasses
