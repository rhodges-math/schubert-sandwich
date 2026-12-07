import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.DescriptorReadout

/-! # A short-package polynomial-time directory gives polynomial workspace -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Read one directory request for an already decoded circuit. -/
def directoryAnswerFor (circuit : ParallelBitCircuit) (query : List Bool) : List Bool :=
  match query with
  | true :: addresses =>
    let layer := Nat.fromBitsLE (pairFst addresses)
    let wire := Nat.fromBitsLE (pairSnd addresses)
    if h : layer < circuit.depth ∧ wire < circuit.width then
      (circuit.gate ⟨layer, h.1⟩ ⟨wire, h.2⟩).code
    else [false, false, false]
  | _ => circuit.dimensions

/-- Decode the uniformity request from its compact canonical word. -/
def parallelDirectoryAnswer (family : ParallelBitFamily) (word : List Bool) : List Bool :=
  directoryAnswerFor (family (pairFst word)) (pairSnd word)

/-- The decoded description agrees with each typed query. -/
theorem parallelDirectoryAnswer_code (family : ParallelBitFamily) (shape : List Bool)
    (query : ParallelDescriptionQuery (family shape)) :
    parallelDirectoryAnswer family (pair shape query.code) = query.answer := by
  simp only [parallelDirectoryAnswer, pairFst_pair, pairSnd_pair]
  cases query with
  | dimensions => rfl
  | instruction layer wire =>
    have h : layer.val < (family shape).depth ∧ wire.val < (family shape).width :=
      ⟨layer.isLt, wire.isLt⟩
    simp only [directoryAnswerFor, ParallelDescriptionQuery.code, pairFst_pair, pairSnd_pair,
      Nat.fromBitsLE_bits, dite_eq_left h, ParallelDescriptionQuery.answer]

/-- Polynomial time on a compact address request yields polynomial space in
one address frame. -/
theorem polynomialSpaceUniform_of_directoryFP (family : ParallelBitFamily)
    (h : parallelDirectoryAnswer family ∈ FP) :
    PolynomialSpaceUniform family := by
  let operation := registerTransform h
  obtain ⟨constant, degree, hpos, timeBound⟩ := registerPolynomial_bound operation.timeBound 5
  refine ⟨operation.workCount, operation.machine, constant, degree, hpos, ?_⟩
  intro shape query
  let A := (family shape).addressSpace shape.length
  have ha : 0 < A := by unfold A ParallelBitCircuit.addressSpace; omega
  have timeFits := timeBound A ha _ (query.request_length_le shape)
  have ht := (timeFits.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ha (Nat.le_succ degree))))
  have hw := operation.transcribesWithin (pair shape query.code)
  rw [parallelDirectoryAnswer_code] at hw
  exact ⟨fun cfg hrun => decisionWindow_mono (hw.1 cfg hrun) ht, hw.2⟩

end RelativizedClasses
