import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.SharedInputBank
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.BitTests

/-! # Check candidate exponents against each canonical sparse query record -/

namespace RelativizedClasses

open Complexity

/-- Static bits of an addressed query. Exponent one and two occupy consecutive addresses. -/
structure SturmExpectedExponent where
  /-- Whether a query address is active. -/
  valid : ℕ → Bool
  /-- The expected binary digit at a query and exponent bit address. -/
  bit : ℕ → ℕ → Bool

/-- Compare each real exponent bit and ignore capacity padding. -/
def sturmExponentMismatchRoute (t c m : ℕ) (exponent : ℕ → ℕ → ℕ)
    (expected : SturmExpectedExponent) (wire : ℕ) : AddressedGate :=
  let slot := wire / 2 ^ c
  let b := wire % 2 ^ c
  if b < 2 * m then
    let addr := exponent (slot / 2 ^ t) b
    if expected.bit (slot % 2 ^ t) b then .neg addr else .copy addr
  else .constant false

/-- One balanced comparison per candidate and query, in row-major order. -/
abbrev sturmExponentMismatchFrame (S : LayerSchedule) (q t c m : ℕ) (exponent : ℕ → ℕ → ℕ)
    (expected : SturmExpectedExponent) : LayerSchedule :=
  S.routeInto ((balancedDisjunction c).replicate (2 ^ q * 2 ^ t))
    (sturmExponentMismatchRoute t c m exponent expected)

/-- Invalid query records never match. -/
def sturmExponentMatchRoute (t c : ℕ) (expected : SturmExpectedExponent) (wire : ℕ)
    : AddressedGate :=
  if expected.valid (wire % 2 ^ t) then .neg (wire * 2 ^ c) else .constant false

/-- Compare the exponent bits in each row with those of each valid sparse query. -/
def sturmExponentMatch (S : LayerSchedule) (q t c m : ℕ) (exponent : ℕ → ℕ → ℕ)
    (expected : SturmExpectedExponent) : LayerSchedule :=
  (sturmExponentMismatchFrame S q t c m exponent expected).routeInto
    (bitSource (2 ^ q * 2 ^ t)) (sturmExponentMatchRoute t c expected)

private theorem sturmExponentMismatchEval (S : LayerSchedule) {q t c m : ℕ}
    (exponent : ℕ → ℕ → ℕ) (expected : SturmExpectedExponent) (input : Fin S.literalCount → Bool)
    (row : Fin (2 ^ q)) (query : Fin (2 ^ t)) :
    let slot : Fin (2 ^ q * 2 ^ t) := ⟨row.val * 2 ^ t + query.val, block_address_lt row query⟩
    let T := sturmExponentMismatchFrame S q t c m exponent expected
    T.contents input T.depth (slot.val * 2 ^ c) =
      decide (∃ b : Fin (2 ^ c), b.val < 2 * m ∧
        S.contents input S.depth (exponent row.val b.val) ≠ expected.bit query.val b.val) := by
  intro slot T
  let V := balancedDisjunction c
  let read := S.contents input S.depth
  let route := sturmExponentMismatchRoute t c m exponent expected
  let args := fun slot : Fin (2 ^ q * 2 ^ t) => fun j : Fin V.literalCount =>
    (route (slot.val * 2 ^ c + j.val)).eval read
  have hLoad : (fun i : Fin (V.replicate (2 ^ q * 2 ^ t)).literalCount => (route i.val).eval read) =
      V.packBlocks args := by
    funext i
    obtain ⟨k, b, hi⟩ := exists_block_address i
    simp only [LayerSchedule.packBlocks, hi, block_address_div k b, block_address_mod k b,
      dite_eq_left (show b.val < V.literalCount from b.isLt), args]
    rfl
  have hRoute := LayerSchedule.routeInto_contents S (V.replicate (2 ^ q * 2 ^ t)) route input
  change T.contents input T.depth = _ at hRoute
  rw [hLoad] at hRoute
  let zero : Fin V.width := ⟨0, Nat.two_pow_pos c⟩
  refine (congrFun hRoute (slot.val * V.width + zero.val)).trans
    ((V.replicate_contents args V.depth slot zero).trans
    ((V.eval_eq_contents (args slot) (0 : Fin 1)).symm.trans
    ((balancedDisjunction_eval (args slot)).trans ?_)))
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  apply exists_congr
  intro b
  change (route (slot.val * 2 ^ c + b.val)).eval read = true ↔
    b.val < 2 * m ∧ read (exponent row.val b.val) ≠ expected.bit query.val b.val
  unfold route sturmExponentMismatchRoute
  dsimp only
  rw [block_address_div slot b, block_address_mod slot b,
    show slot.val / 2 ^ t = row.val from block_address_div row query,
    show slot.val % 2 ^ t = query.val from block_address_mod row query]
  by_cases hb : b.val < 2 * m
  · cases expected.bit query.val b.val <;> simp [hb, AddressedGate.eval]
  · simp [hb, AddressedGate.eval]

/-- A row-to-query match bit is true exactly when the query is valid and all its exponent bits agree
with the row. -/
theorem sturmExponentMatch_read (S : LayerSchedule) {q t c m : ℕ} (hCapacity : 2 * m ≤ 2 ^ c)
    (exponent : ℕ → ℕ → ℕ) (expected : SturmExpectedExponent) (input : Fin S.literalCount → Bool)
    (row : Fin (2 ^ q)) (query : Fin (2 ^ t)) :
    let T := sturmExponentMatch S q t c m exponent expected
    T.contents input T.depth (row.val * 2 ^ t + query.val) =
      decide (expected.valid query.val = true ∧
        ∀ b < 2 * m, S.contents input S.depth (exponent row.val b) = expected.bit query.val b) := by
  intro T
  let K := sturmExponentMismatchFrame S q t c m exponent expected
  let k : Fin (2 ^ q * 2 ^ t) := ⟨row.val * 2 ^ t + query.val, block_address_lt row query⟩
  have hRoute := LayerSchedule.routeInto_contents K (bitSource (2 ^ q * 2 ^ t))
    (sturmExponentMatchRoute t c expected) input
  refine (congrFun hRoute k.val).trans ((bitSource_contents _ k).trans ?_)
  change (sturmExponentMatchRoute t c expected k.val).eval (K.contents input K.depth) = _
  have hIndex : k.val % 2 ^ t = query.val := block_address_mod row query
  by_cases hValid : expected.valid query.val = true
  · rw [sturmExponentMatchRoute, hIndex, ite_eq_left hValid, AddressedGate.eval]
    have hBad : K.contents input K.depth (k.val * 2 ^ c) =
        decide (∃ b : Fin (2 ^ c), b.val < 2 * m ∧
          S.contents input S.depth (exponent row.val b.val) ≠ expected.bit query.val b.val) :=
      sturmExponentMismatchEval S (c := c) exponent expected input row query
    rw [hBad]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true_eq_eq_false, decide_eq_false_iff_not, decide_eq_true_eq,
      hValid, true_and]
    constructor
    · intro hn b hb
      apply of_not_not
      intro he
      exact hn ⟨⟨b, hb.trans_le hCapacity⟩, hb, he⟩
    · intro he hm
      obtain ⟨b, hb, hn⟩ := hm
      exact hn (he b.val hb)
  · rw [sturmExponentMatchRoute, hIndex, ite_eq_right hValid, AddressedGate.eval]
    simp [hValid]

end RelativizedClasses
