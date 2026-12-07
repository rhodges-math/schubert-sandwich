import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.Disjunction
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.CarriedRegisters
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Product.Arms

/-! # One-hot selection of the first passing candidate -/

namespace RelativizedClasses

/-- The blocks compute disjunctions of initial segments of the flag list. -/
abbrev prefixFlagBank (q : ℕ) : LayerSchedule := (balancedDisjunction q).replicate (2 ^ q)

/-- In block i, load the flags strictly preceding i. -/
def prefixFlagRoute (q wire : ℕ) : AddressedGate :=
  if wire % (2 ^ q) < wire / (2 ^ q) then .copy (wire % (2 ^ q)) else .constant false

/-- Retain the input flags while computing all initial segment disjunctions. -/
abbrev prefixFlagStage (q : ℕ) : LayerSchedule :=
  (bitSource (2 ^ q)).routeInto ((prefixFlagBank q).carryAlong (2 ^ q))
    ((prefixFlagBank q).carryRoute (prefixFlagRoute q) AddressedGate.copy)

/-- Combine each passing flag with the absence of earlier passing flags. -/
def firstPassingTailGate (q layer wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  if layer = 0 then
    if wire < n then .neg (wire * n)
    else if wire < 2 * n then .copy (n * n + (wire - n))
    else .constant false
  else if wire < n then .conj wire (n + wire) else .constant false

/-- The first successful candidate is the only true bit in the output. -/
abbrev firstPassingSchedule (q : ℕ) : LayerSchedule :=
  let s := prefixFlagStage q
  s.append 2 (2 ^ q) ((Nat.le_add_left (2 ^ q) (2 ^ q * 2 ^ q)).trans (le_max_right _ _))
    (firstPassingTailGate q)

private def prefixFlagInputs {q : ℕ} (flags : Fin (2 ^ q) → Bool) (block bit : Fin
    (2 ^ q)) : Bool :=
  if bit.val < block.val then flags bit else false

private theorem prefixFlagRoute_packed {q : ℕ} (flags : Fin (2 ^ q) → Bool) :
    (fun w : Fin (prefixFlagBank q).literalCount =>
      (prefixFlagRoute q w.val).eval ((bitSource _).contents flags 0)) =
      (balancedDisjunction q).packBlocks (prefixFlagInputs flags) := by
  funext wire
  obtain ⟨i, j, h⟩ := exists_block_address wire
  simp only [prefixFlagRoute, LayerSchedule.packBlocks, h, block_address_div i j,
    block_address_mod i j,
    dite_eq_left j.isLt, prefixFlagInputs]
  by_cases hb : j.val < i.val
  · rw [ite_eq_left hb, ite_eq_left hb, AddressedGate.eval]
    exact bitSource_contents flags j
  · rw [ite_eq_right hb, ite_eq_right hb, AddressedGate.eval]

private theorem prefixFlagStage_bits {q : ℕ} (flags : Fin (2 ^ q) → Bool) (i : Fin (2 ^ q)) :
    let s := prefixFlagStage q
    let n := 2 ^ q
    s.contents flags s.depth (i.val * n) =
      decide (∃ j : Fin n, j.val < i.val ∧ flags j = true) ∧
    s.contents flags s.depth (n * n + i.val) = flags i := by
  let args := prefixFlagInputs flags
  let A := balancedDisjunction q
  let B := prefixFlagBank q
  let S := prefixFlagStage q
  dsimp only
  change ((bitSource (2 ^ q)).routeInto (B.carryAlong (2 ^ q))
    (B.carryRoute (prefixFlagRoute q) AddressedGate.copy)).contents flags _ _ = _ ∧ _
  rw [LayerSchedule.routeCarryAlong_contents, prefixFlagRoute_packed]
  have copyFlags : (fun j : Fin (2 ^ q) => (AddressedGate.copy j.val).eval
      ((bitSource (2 ^ q)).contents flags 0)) = flags := funext (bitSource_contents flags)
  rw [copyFlags]
  constructor
  · let s : Fin (2 ^ q) := 0
    have hpos : i.val * 2 ^ q + s.val < B.width := block_address_lt i s
    change (B.carryAlong (2 ^ q)).contents (B.carryInputs (A.packBlocks args) flags) B.depth
      (i.val * 2 ^ q + s.val) = _
    rw [B.carryAlong_core _ _ hpos, A.replicate_contents args A.depth i s]
    change A.contents (args i) A.depth ((0 : Fin 1).val) = _
    rw [← A.eval_eq_contents (args i) (0 : Fin 1), balancedDisjunction_eval]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨j, hj⟩
      have h : j.val < i.val ∧ flags j = true := by
        simpa [args, prefixFlagInputs] using hj
      exact ⟨j, h⟩
    · rintro ⟨j, hj, hf⟩
      exact ⟨j, by simpa [args, prefixFlagInputs, hj] using hf⟩
  · exact B.carryAlong_retained (A.packBlocks args) flags le_rfl i

/-- The selected slot passes, and no smaller slot does. -/
theorem firstPassingSchedule_eval {q : ℕ} (flags : Fin (2 ^ q) → Bool) (i : Fin (2 ^ q)) :
    (firstPassingSchedule q).circuit.eval flags i =
      (flags i && !(decide (∃ j : Fin (2 ^ q), j.val < i.val ∧ flags j = true))) := by
  let S := prefixFlagStage q
  let T := firstPassingSchedule q
  let n := 2 ^ q
  have hsize : n * n + n ≤ S.width := le_max_right _ _
  have hi : i.val < S.width := i.isLt.trans_le ((Nat.le_add_left _ _).trans hsize)
  have hn : n + i.val < S.width := by
    have hn' : n ≤ n * n := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos q)
    have he := Nat.add_lt_add_left i.isLt n
    omega
  have hfront (w : ℕ) (hw : w < S.width) :
      T.contents flags (S.depth + 1) w =
        (firstPassingTailGate q 0 w).eval (S.contents flags S.depth) := by
    have h := S.contents_append_next 2 n T.resultCount_le (firstPassingTailGate q)
      flags (step := 0) (by decide) hw
    simpa only [Nat.add_zero, Nat.zero_add,
      S.contents_append_initial 2 n T.resultCount_le (firstPassingTailGate q) flags S.depth
        le_rfl] using h
  have hout := S.contents_append_next 2 n T.resultCount_le (firstPassingTailGate q)
    flags (step := 1) (by decide) hi
  rw [LayerSchedule.eval_eq_contents]
  change T.contents flags (S.depth + 1 + 1) i.val = _
  rw [hout, firstPassingTailGate, ite_eq_right (by decide : (1 : ℕ) ≠ 0),
    ite_eq_left i.isLt, AddressedGate.eval, hfront _ hi, hfront _ hn]
  have pos : ¬ n + i.val < n := by omega
  have inside : n + i.val < 2 * n := by have hh := i.isLt; omega
  have hEq : n + i.val - 2 ^ q = i.val := Nat.add_sub_cancel_left n i.val
  rw [show (firstPassingTailGate q 0 i.val).eval (S.contents flags S.depth) =
    !(S.contents flags S.depth (i.val * n)) by simp [firstPassingTailGate, n, i.isLt,
      AddressedGate.eval]]
  rw [show (firstPassingTailGate q 0 (n + i.val)).eval (S.contents flags S.depth) =
    S.contents flags S.depth (n * n + i.val) by
      simp only [firstPassingTailGate, ite_true, ite_eq_right (show ¬ n + i.val < 2 ^ q from pos),
        ite_eq_left (show n + i.val < 2 * 2 ^ q from inside), AddressedGate.eval, hEq]
      rfl]
  obtain ⟨h₁, h₂⟩ := prefixFlagStage_bits flags i
  rw [h₁, h₂, Bool.and_comm]

end RelativizedClasses
