import SchubertSandwich.RelativizedClasses.IndexedParallel

/-! # Sequential trace of one parallel output

The interpreter checks one wire at a time and never stores an entire layer. A binary gate first
pushes the address of the second operand. After the first operand returns, that address is replaced
by the computed bit while the second operand is evaluated.
-/

namespace RelativizedClasses

/-- The unfinished part of a Boolean gate computation. -/
inductive ParallelReadFrame (width : ℕ)
  | neg
  | conjFirst (layer : ℕ) (right : Fin width)
  | disjFirst (layer : ℕ) (right : Fin width)
  | conjSecond (left : Bool)
  | disjSecond (left : Bool)

/-- A wire to evaluate or a returned bit, together with pending work. -/
inductive ParallelReadState (width : ℕ)
  | read (layer : ℕ) (wire : Fin width) (stack : List (ParallelReadFrame width))
  | ret (value : Bool) (stack : List (ParallelReadFrame width))

/-- The number of frames present in the readout state. -/
def ParallelReadState.stackLength {width : ℕ} : ParallelReadState width → ℕ
  | .read _ _ stack => stack.length
  | .ret _ stack => stack.length

/-- One step of the depth-first interpreter, with a designated bit as its final result. -/
def ParallelBitCircuit.readStep (circuit : ParallelBitCircuit)
    (literals : Fin circuit.literalCount → Bool) :
    ParallelReadState circuit.width → Option (ParallelReadState circuit.width)
  | .read 0 wire stack => some (.ret (circuit.layer literals 0 wire) stack)
  | .read (layer + 1) wire stack =>
    if h : layer < circuit.depth then
      match circuit.gate ⟨layer, h⟩ wire with
      | .constant value => some (.ret value stack)
      | .copy source => some (.read layer source stack)
      | .neg source => some (.read layer source (.neg :: stack))
      | .conj left right => some (.read layer left (.conjFirst layer right :: stack))
      | .disj left right => some (.read layer left (.disjFirst layer right :: stack))
    else some (.ret false stack)
  | .ret _ [] => none
  | .ret value (.neg :: stack) => some (.ret (!value) stack)
  | .ret value (.conjFirst layer right :: stack) =>
    some (.read layer right (.conjSecond value :: stack))
  | .ret value (.disjFirst layer right :: stack) =>
    some (.read layer right (.disjSecond value :: stack))
  | .ret value (.conjSecond left :: stack) => some (.ret (left && value) stack)
  | .ret value (.disjSecond left :: stack) => some (.ret (left || value) stack)

/-- A finite interpreter run whose steps stay in the given stack bound. -/
def ParallelBitCircuit.BoundedReadTrace (circuit : ParallelBitCircuit)
    (literals : Fin circuit.literalCount → Bool) (stackBound : ℕ) :
    ParallelReadState circuit.width → ParallelReadState circuit.width → Prop :=
  Relation.ReflTransGen fun start finish =>
    circuit.readStep literals start = some finish ∧
      start.stackLength ≤ stackBound ∧ finish.stackLength ≤ stackBound

namespace ParallelBitCircuit

private theorem readTrace_single {circuit : ParallelBitCircuit}
    {literals : Fin circuit.literalCount → Bool} {stackBound : ℕ}
    {start finish : ParallelReadState circuit.width}
    (step : circuit.readStep literals start = some finish)
    (hstart : start.stackLength ≤ stackBound) (hfinish : finish.stackLength ≤ stackBound) :
    circuit.BoundedReadTrace literals stackBound start finish :=
  Relation.ReflTransGen.single ⟨step, hstart, hfinish⟩

private theorem readTrace_mono {circuit : ParallelBitCircuit}
    {literals : Fin circuit.literalCount → Bool} {oldBound newBound : ℕ}
    {start finish : ParallelReadState circuit.width}
    (trace : circuit.BoundedReadTrace literals oldBound start finish)
    (hle : oldBound ≤ newBound) :
    circuit.BoundedReadTrace literals newBound start finish := by
  unfold BoundedReadTrace at trace ⊢
  exact Relation.ReflTransGen.mono
    (fun _ _ ⟨step, hstart, hfinish⟩ => ⟨step, hstart.trans hle, hfinish.trans hle⟩)
    start finish trace

/-- The interpreter evaluates one wire, using at most one additional frame per lower layer. -/
theorem readTrace_layer (circuit : ParallelBitCircuit)
    (literals : Fin circuit.literalCount → Bool) (layer : ℕ) (wire : Fin circuit.width)
    (stack : List (ParallelReadFrame circuit.width)) :
    circuit.BoundedReadTrace literals (layer + stack.length)
      (.read layer wire stack) (.ret (circuit.layer literals layer wire) stack) := by
  induction layer generalizing wire stack with
  | zero =>
    refine readTrace_single rfl ?_ ?_ <;>
      (simp only [ParallelReadState.stackLength]; omega)
  | succ layer ih =>
    by_cases h : layer < circuit.depth
    · cases gate_eq : circuit.gate ⟨layer, h⟩ wire with
      | constant value =>
        simp only [ParallelBitCircuit.layer, dite_eq_left h, gate_eq, ParallelBitGate.eval]
        refine readTrace_single ?_ ?_ ?_
        · simp [readStep, h, gate_eq]
        · simp only [ParallelReadState.stackLength]
          omega
        · simp only [ParallelReadState.stackLength]
          omega
      | copy source =>
        simp only [ParallelBitCircuit.layer, dite_eq_left h, gate_eq, ParallelBitGate.eval]
        refine Relation.ReflTransGen.trans
          (b := .read layer source stack) (readTrace_single ?_ ?_ ?_) ?_
        · simp [readStep, h, gate_eq]
        · simp only [ParallelReadState.stackLength]
          omega
        · simp only [ParallelReadState.stackLength]
          omega
        · exact readTrace_mono (ih source stack) (by omega)
      | neg source =>
        simp only [ParallelBitCircuit.layer, dite_eq_left h, gate_eq, ParallelBitGate.eval]
        refine Relation.ReflTransGen.trans
          (b := .read layer source (.neg :: stack)) (readTrace_single ?_ ?_ ?_) ?_
        · simp [readStep, h, gate_eq]
        · simp only [ParallelReadState.stackLength]
          omega
        · simp only [ParallelReadState.stackLength, List.length_cons]
          omega
        refine Relation.ReflTransGen.trans
          (b := .ret (circuit.layer literals layer source) (.neg :: stack)) ?_ ?_
        · exact readTrace_mono (ih source _) (by simp only [List.length_cons]; omega)
        · refine readTrace_single rfl ?_ ?_ <;>
          (simp only [ParallelReadState.stackLength, List.length_cons]; omega)
      | conj left right =>
        simp only [ParallelBitCircuit.layer, dite_eq_left h, gate_eq, ParallelBitGate.eval]
        let leftBit := circuit.layer literals layer left
        let rightBit := circuit.layer literals layer right
        refine Relation.ReflTransGen.trans
          (b := .read layer left (.conjFirst layer right :: stack))
          (readTrace_single ?_ ?_ ?_) ?_
        · simp [readStep, h, gate_eq]
        · simp only [ParallelReadState.stackLength]
          omega
        · simp only [ParallelReadState.stackLength, List.length_cons]
          omega
        refine Relation.ReflTransGen.trans
          (b := .ret leftBit (.conjFirst layer right :: stack)) ?_ ?_
        · exact readTrace_mono (ih left _) (by simp only [List.length_cons]; omega)
        refine Relation.ReflTransGen.trans
          (b := .read layer right (.conjSecond leftBit :: stack))
          (readTrace_single rfl ?_ ?_) ?_
        · simp only [ParallelReadState.stackLength, List.length_cons]
          omega
        · simp only [ParallelReadState.stackLength, List.length_cons]
          omega
        refine Relation.ReflTransGen.trans
          (b := .ret rightBit (.conjSecond leftBit :: stack)) ?_ ?_
        · exact readTrace_mono (ih right _) (by simp only [List.length_cons]; omega)
        · refine readTrace_single rfl ?_ ?_ <;>
          (simp only [ParallelReadState.stackLength, List.length_cons]; omega)
      | disj left right =>
        simp only [ParallelBitCircuit.layer, dite_eq_left h, gate_eq, ParallelBitGate.eval]
        let leftBit := circuit.layer literals layer left
        let rightBit := circuit.layer literals layer right
        refine Relation.ReflTransGen.trans
          (b := .read layer left (.disjFirst layer right :: stack))
          (readTrace_single ?_ ?_ ?_) ?_
        · simp [readStep, h, gate_eq]
        · simp only [ParallelReadState.stackLength]
          omega
        · simp only [ParallelReadState.stackLength, List.length_cons]
          omega
        refine Relation.ReflTransGen.trans
          (b := .ret leftBit (.disjFirst layer right :: stack)) ?_ ?_
        · exact readTrace_mono (ih left _) (by simp only [List.length_cons]; omega)
        refine Relation.ReflTransGen.trans
          (b := .read layer right (.disjSecond leftBit :: stack))
          (readTrace_single rfl ?_ ?_) ?_
        · simp only [ParallelReadState.stackLength, List.length_cons]
          omega
        · simp only [ParallelReadState.stackLength, List.length_cons]
          omega
        refine Relation.ReflTransGen.trans
          (b := .ret rightBit (.disjSecond leftBit :: stack)) ?_ ?_
        · exact readTrace_mono (ih right _) (by simp only [List.length_cons]; omega)
        · refine readTrace_single rfl ?_ ?_ <;>
          (simp only [ParallelReadState.stackLength, List.length_cons]; omega)
    · simp only [ParallelBitCircuit.layer, dite_eq_right h]
      refine readTrace_single ?_ ?_ ?_
      · simp [readStep, h]
      · simp only [ParallelReadState.stackLength]
        omega
      · simp only [ParallelReadState.stackLength]
        omega

/-- Starting at the output wire, the interpreter terminates with its value and an empty stack. -/
theorem readTrace_eval (circuit : ParallelBitCircuit)
    (literals : Fin circuit.literalCount → Bool) (index : Fin circuit.resultCount) :
    circuit.BoundedReadTrace literals circuit.depth
      (.read circuit.depth (Fin.castLE circuit.resultCount_le index) [])
      (.ret (circuit.eval literals index) []) := by
  simpa only [List.length_nil, Nat.add_zero, ParallelBitCircuit.eval] using
    circuit.readTrace_layer literals circuit.depth (Fin.castLE circuit.resultCount_le index) []

end ParallelBitCircuit

/-- The remaining layer address in a frame, if it has one. -/
def ParallelReadFrame.savedLayer {width : ℕ} : ParallelReadFrame width → ℕ
  | .conjFirst layer _ | .disjFirst layer _ => layer
  | _ => 0

/-- Every live or pending layer address is at most the initial circuit depth. -/
def ParallelReadState.LayersFit {width : ℕ} (depth : ℕ) : ParallelReadState width → Prop
  | .read layer _ stack => layer ≤ depth ∧ ∀ frame ∈ stack, frame.savedLayer ≤ depth
  | .ret _ stack => ∀ frame ∈ stack, frame.savedLayer ≤ depth

/-- An evaluation step never increases the bound on the live and pending layer addresses. -/
theorem ParallelBitCircuit.readStep_layersFit {circuit : ParallelBitCircuit}
    {literals : Fin circuit.literalCount → Bool} {start finish : ParallelReadState circuit.width}
    (step : circuit.readStep literals start = some finish)
    (fits : start.LayersFit circuit.depth) : finish.LayersFit circuit.depth := by
  cases start with
  | read layer wire stack =>
    obtain ⟨_, stackBound⟩ := fits
    cases layer with
    | zero =>
      simp only [readStep, Option.some.injEq] at step
      subst finish
      exact stackBound
    | succ layer =>
      by_cases inside : layer < circuit.depth
      · cases gate_eq : circuit.gate ⟨layer, inside⟩ wire <;>
          simp only [readStep, dite_eq_left inside, gate_eq, Option.some.injEq] at step <;>
          subst finish
        all_goals
          simpa [ParallelReadState.LayersFit, ParallelReadFrame.savedLayer, inside.le]
            using stackBound
      · simp only [readStep, dite_eq_right inside, Option.some.injEq] at step
        subst finish
        exact stackBound
  | ret bit stack =>
    cases stack with
    | nil => simp [readStep] at step
    | cons frame rest =>
      cases frame <;> simp only [readStep, Option.some.injEq] at step <;> subst finish
      all_goals simpa [ParallelReadState.LayersFit, ParallelReadFrame.savedLayer] using fits

/-- Encode a frame by its operation tag, followed when necessary by two addresses. -/
def ParallelReadFrame.code {width : ℕ} : ParallelReadFrame width → List Bool
  | .neg => [false, false, false]
  | .conjFirst layer right => [false, true, false] ++ Complexity.pair layer.bits right.val.bits
  | .disjFirst layer right => [false, true, true] ++ Complexity.pair layer.bits right.val.bits
  | .conjSecond value => [true, false, value]
  | .disjSecond value => [true, true, value]

/-- A frame address fits the bound needed for an indexed readout machine. -/
theorem ParallelReadFrame.code_length_le {width depth : ℕ} (frame : ParallelReadFrame width)
    (bounded : frame.savedLayer ≤ depth) :
    frame.code.length ≤ 5 + 2 * depth.size + width.size := by
  cases frame with
  | neg | conjSecond | disjSecond =>
    simp only [code, List.length_cons, List.length_nil]
    omega
  | conjFirst layer wire | disjFirst layer wire =>
    have layerSize := Nat.size_le_size bounded
    have wireSize := Nat.size_le_size (Nat.le_of_lt wire.isLt)
    simp only [savedLayer] at layerSize
    simp only [code, List.length_append, List.length_cons, List.length_nil,
      Complexity.pair_length, Nat.size_eq_bits_len]
    omega

/-- The tape word for the pending frames, with each encoded frame self-delimited. -/
def parallelStackCode {width : ℕ} (stack : List (ParallelReadFrame width)) : List Bool :=
  stack.flatMap fun frame => Complexity.delimit frame.code

/-- The stack occupies at most one uniformly bounded word per pending frame. -/
theorem parallelStackCode_length_le {width depth : ℕ} (stack : List (ParallelReadFrame width))
    (bounded : ∀ frame ∈ stack, frame.savedLayer ≤ depth) :
    (parallelStackCode stack).length ≤ stack.length * (12 + 4 * depth.size + 2 * width.size) := by
  induction stack with
  | nil => simp [parallelStackCode]
  | cons frame rest ih =>
    have hframe := frame.code_length_le (bounded frame (List.mem_cons_self ..))
    have hrest := ih (fun f hf => bounded f (List.mem_cons_of_mem _ hf))
    simp only [parallelStackCode, List.flatMap_cons, List.length_append, List.length_cons,
      Complexity.delimit_length, Nat.succ_mul] at hrest ⊢
    omega

end RelativizedClasses
