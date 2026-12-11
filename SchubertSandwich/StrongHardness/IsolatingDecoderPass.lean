import SchubertSandwich.StrongHardness.IsolatingDecoderQuery
import Complexitylib.Classes.P

/-! # One pass of the isolating decoder

The decoder input pairs the unary length with the advice. A state of the pass carries the
input and the bits read so far. Each step forms the isolation query for the next coordinate
and appends the oracle's answer, raising a flag once all coordinates are read.
-/

namespace StrongHardness

open Complexity

private theorem fp_comp {f g : List Bool → List Bool} (hf : f ∈ FP) (hg : g ∈ FP) :
    (fun z => g (f z)) ∈ FP :=
  mem_FP_comp hf hg

/-- The length field of the decoder input, read in unary. -/
def decoderInputLength (raw : List Bool) : ℕ := (pairFst raw).length

/-- The rank of the decoder input: the binary rank of the advice, capped at the length. -/
def decoderInputRank (raw : List Bool) : ℕ :=
  min (Nat.fromBitsLE (pairFst (pairSnd raw))) (decoderInputLength raw)

/-- The isolation query of the decoder input at a coordinate. -/
def decoderQueryAt (raw : List Bool) (j : ℕ) : List Bool :=
  pair (List.replicate (decoderInputRank raw) true)
    (pair (List.replicate (decoderInputLength raw) true)
      (pair (pairSnd (pairSnd raw)) (List.replicate j true)))

/-- On the unary length paired with the advice, the decoder asks the isolation query. -/
theorem decoderQueryAt_advice {n L p r : ℕ} (hn : n ≤ L) (j : ℕ) :
    decoderQueryAt (pair (List.replicate L true) (decoderAdvice n p r)) j =
      isolationQuery n L p r j := by
  simp [decoderQueryAt, decoderInputRank, decoderInputLength, decoderAdvice, isolationQuery,
    Nat.fromBitsLE_bits, hn]

/-- Forming the query from polynomial-time input and coordinate is polynomial time. -/
theorem decoderQueryAt_mem_FP {R : List Bool → List Bool} {J : List Bool → ℕ}
    (hR : R ∈ FP) (hJ : UnaryFn J) : (fun z => decoderQueryAt (R z) (J z)) ∈ FP := by
  have hlen : UnaryFn fun z => decoderInputLength (R z) :=
    UnaryFn.length (fp_comp hR pairFst_mem_FP)
  have hadv := fp_comp hR pairSnd_mem_FP
  have hrank : UnaryFn fun z => decoderInputRank (R z) :=
    UnaryFn.fromBitsLE_min (fp_comp hadv pairFst_mem_FP) hlen
  exact Cobham.pairFn_mem_FP (hrank.replicate_mem_FP true)
    (Cobham.pairFn_mem_FP (hlen.replicate_mem_FP true)
      (Cobham.pairFn_mem_FP (fp_comp hadv pairSnd_mem_FP) (hJ.replicate_mem_FP true)))

/-- A state of the pass: the completion flag, the decoder input and the bits read so far. -/
def decoderState (done : Bool) (raw received : List Bool) : List Bool :=
  pair [done] (pair raw received)

/-- The decoder input and the bits read so far, also for the initial accumulator. -/
def decoderFields (word : List Bool) : List Bool × List Bool :=
  if pairFst word = [] then (pairSnd word, [])
  else (pairFst (pairSnd word), pairSnd (pairSnd word))

/-- The initial accumulator holds the decoder input and no bits. -/
@[simp] theorem decoderFields_init (raw : List Bool) :
    decoderFields (pair [] raw) = (raw, []) := by
  simp [decoderFields]

/-- Reading a constructed state recovers its input and bits. -/
@[simp] theorem decoderFields_state (done : Bool) (raw received : List Bool) :
    decoderFields (decoderState done raw received) = (raw, received) := by
  simp [decoderFields, decoderState]

/-- Both fields of the accumulator are read in polynomial time. -/
theorem decoderFields_FP {f : List Bool → List Bool} (hf : f ∈ FP) :
    (fun z => (decoderFields (f z)).1) ∈ FP ∧ (fun z => (decoderFields (f z)).2) ∈ FP := by
  have hfirst := fp_comp hf pairFst_mem_FP
  have hrest := fp_comp hf pairSnd_mem_FP
  have he := FPPred.eq (UnaryFn.length hfirst) (UnaryFn.const 0)
  have hguard : FPPred (fun z => pairFst (f z) = []) :=
    he.of_iff fun z => List.length_eq_zero_iff
  refine ⟨mem_FP_of_eq (hguard.ite_mem_FP hrest (fp_comp hrest pairFst_mem_FP)) ?_,
    mem_FP_of_eq (hguard.ite_mem_FP (constFn_mem_FP []) (fp_comp hrest pairSnd_mem_FP)) ?_⟩
  all_goals
    intro z
    by_cases hz : pairFst (f z) = [] <;> simp only [decoderFields, hz, ↓reduceIte]

/-- The query for the next coordinate, with empty advice for the test. -/
def decoderQuery (word : List Bool) : List Bool :=
  pair (decoderQueryAt (decoderFields word).1 (decoderFields word).2.length) []

/-- The next query is computed in polynomial time. -/
theorem decoderQuery_mem_FP : decoderQuery ∈ FP := by
  obtain ⟨hraw, hrec⟩ := decoderFields_FP id_mem_FP
  exact Cobham.pairFn_mem_FP (decoderQueryAt_mem_FP hraw (UnaryFn.length hrec))
    (constFn_mem_FP [])

/-- Append the answered bit and raise the flag once all coordinates are read. -/
def decoderNext (word : List Bool) (bit : Bool) : List Bool :=
  decoderState
    (decide (decoderInputLength (decoderFields word).1 ≤ ((decoderFields word).2 ++ [bit]).length))
    (decoderFields word).1 ((decoderFields word).2 ++ [bit])

/-- The update after one answer is polynomial time. -/
theorem decoderNext_mem_FP :
    (fun z => decoderNext (pairSnd z) ((pairFst z)[0]?.getD false)) ∈ FP := by
  obtain ⟨hraw, hrec⟩ := decoderFields_FP pairSnd_mem_FP
  have hbit := getBit_mem_FP pairFst_mem_FP (UnaryFn.const 0)
  have hnext := Cobham.appendFn_mem_FP hrec hbit
  have hdone := (FPPred.le (UnaryFn.length (fp_comp hraw pairFst_mem_FP))
    (UnaryFn.length hnext)).flag_mem_FP
  exact Cobham.pairFn_mem_FP hdone (Cobham.pairFn_mem_FP hraw hnext)

/-- The accumulator after reading `i` coordinates of the word. -/
def decoderRun (raw word : List Bool) (i : ℕ) : List Bool :=
  if i = 0 then pair [] raw else decoderState (decide (word.length ≤ i)) raw (word.take i)

/-- The accumulator holds the input and the coordinates read so far. -/
@[simp] theorem decoderFields_run (raw word : List Bool) (i : ℕ) :
    decoderFields (decoderRun raw word i) = (raw, word.take i) := by
  by_cases h : i = 0
  · subst i
    simp [decoderRun]
  · simp only [decoderRun, h, ↓reduceIte, decoderFields_state]

/-- The query after `i` coordinates asks for coordinate `i`. -/
theorem decoderQuery_run (raw word : List Bool) {i : ℕ} (hi : i ≤ word.length) :
    decoderQuery (decoderRun raw word i) = pair (decoderQueryAt raw i) [] := by
  simp only [decoderQuery, decoderFields_run, List.length_take, min_eq_left hi]

/-- Appending the correct bit advances the accumulator by one coordinate. -/
theorem decoderNext_run (raw word : List Bool) (hw : decoderInputLength raw = word.length)
    {i : ℕ} (hi : i < word.length) :
    decoderNext (decoderRun raw word i) word[i] = decoderRun raw word (i + 1) := by
  unfold decoderNext
  rw [decoderFields_run]
  simp only [← List.take_succ_eq_append_getElem hi, List.length_take,
    min_eq_left (Nat.succ_le_of_lt hi), hw]
  unfold decoderRun
  simp only [Nat.add_one_ne_zero, ↓reduceIte]

/-- The flag is raised exactly at the last coordinate. -/
theorem decoderRun_stop (raw word : List Bool) {i : ℕ} (hi : 0 < i) (hi' : i ≤ word.length) :
    (decoderRun raw word i).head? = some true ↔ i = word.length := by
  unfold decoderRun decoderState
  rw [ite_eq_right hi.ne']
  simp only [pair_cons_eq, List.head?_cons, Option.some.injEq, decide_eq_true_eq]
  omega

/-- After all coordinates the accumulator is the completed state. -/
theorem decoderRun_finish (raw word : List Bool) (hw : 0 < word.length) :
    decoderRun raw word word.length = decoderState true raw word := by
  simp [decoderRun, hw.ne']

/-- The accumulators stay linear in the input and the word. -/
theorem decoderRun_length_le (raw word : List Bool) (i : ℕ) :
    (decoderRun raw word i).length ≤ 2 * raw.length + word.length + 6 := by
  unfold decoderRun
  split
  · simp only [pair_length, List.length_nil]
    omega
  · unfold decoderState
    simp only [pair_length, List.length_cons, List.length_nil, List.length_take]
    have h : min i word.length ≤ word.length := min_le_right _ _
    omega

end StrongHardness
