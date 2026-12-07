import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.ExponentMatchDirectory
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Moment.Match

/-! # Generate binary query keys from the packed candidate exponents -/

namespace RelativizedClasses

open Complexity

/-- Enable a match wire only in the bit planes where that query index has a one. -/
def sturmKeyTermRoute (t wire : ℕ) : AddressedGate :=
  let width := 2 ^ t
  let keyAddress := wire / width
  let keyBit := keyAddress % width
  let query := wire % width
  if query.testBit keyBit then .copy (keyAddress / width * width + query)
  else .constant false

/-- Build the per-query contributions to the binary key of each exponent row. -/
abbrev sturmKeyTermFrame (S : LayerSchedule) (q t : ℕ) : LayerSchedule :=
  S.routeInto (bitSource ((2 ^ q * 2 ^ t) * 2 ^ t)) (sturmKeyTermRoute t)

/-- Compute every bit of each unique matching index, padded to a full power of two. -/
def sturmPhysicalKey (S : LayerSchedule) (q t c m : ℕ) (exponent : ℕ → ℕ → ℕ)
    (expected : SturmExpectedExponent) : LayerSchedule :=
  let matchFrame := sturmExponentMatch S q t c m exponent expected
  sturmWordDisjunction (sturmKeyTermFrame matchFrame q t) t (2 ^ q * 2 ^ t)
    (fun keyAddress query => keyAddress * 2 ^ t + query)

/-- An exact key uses the unique valid sparse record agreeing with the row. -/
def SturmUniqueKey {t : ℕ} (expected : SturmExpectedExponent) (m : ℕ)
    (read : ℕ → Bool) (id : Fin (2 ^ t)) : Prop :=
  ∀ query : Fin (2 ^ t),
    (expected.valid query.val = true ∧ ∀ b < 2 * m, read b = expected.bit query.val b) ↔ query = id

/-- When a row has a unique matching query, the physical key circuit returns the bits of that
query's identifier. -/
theorem sturmPhysicalKey_eval (S : LayerSchedule) {q t c m : ℕ} (hCapacity : 2 * m ≤ 2 ^ c)
    (exponent : ℕ → ℕ → ℕ) (expected : SturmExpectedExponent) (input : Fin S.literalCount → Bool)
    (row : Fin (2 ^ q)) (bit id : Fin (2 ^ t))
    (h : SturmUniqueKey expected m (fun b => S.contents input S.depth (exponent row.val b)) id) :
    (sturmPhysicalKey S q t c m exponent expected).circuit.eval input
      ⟨row.val * 2 ^ t + bit.val, block_address_lt row bit⟩ = id.val.testBit bit.val := by
  let M := sturmExponentMatch S q t c m exponent expected
  let T := sturmKeyTermFrame M q t
  let out : Fin (2 ^ q * 2 ^ t) := ⟨row.val * 2 ^ t + bit.val, block_address_lt row bit⟩
  refine (sturmWordDisjunction_eval T t (2 ^ q * 2 ^ t) (fun b j => b * 2 ^ t + j) input
    out).trans ?_
  have hRead (query : Fin (2 ^ t)) : T.contents input T.depth (out.val * 2 ^ t + query.val) =
      if query.val.testBit bit.val then decide (query = id) else false := by
    let i : Fin (T.resultCount) := ⟨out.val * 2 ^ t + query.val, block_address_lt out query⟩
    have hRoute := LayerSchedule.routeInto_contents M (bitSource ((2 ^ q * 2 ^ t) * 2 ^ t))
      (sturmKeyTermRoute t) input
    refine (congrFun hRoute i.val).trans ((bitSource_contents _ i).trans ?_)
    change (sturmKeyTermRoute t (out.val * 2 ^ t + query.val)).eval (M.contents input M.depth) = _
    unfold sturmKeyTermRoute
    dsimp only
    rw [block_address_div out query, block_address_mod out query,
      show out.val / 2 ^ t = row.val from block_address_div row bit,
      show out.val % 2 ^ t = bit.val from block_address_mod row bit]
    by_cases hb : query.val.testBit bit.val = true
    · rw [ite_eq_left hb, ite_eq_left hb, AddressedGate.eval]
      refine (sturmExponentMatch_read S hCapacity exponent expected input row query).trans ?_
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact h query
    · rw [ite_eq_right hb, ite_eq_right hb, AddressedGate.eval]
  apply Bool.eq_iff_iff.mpr
  simp only [hRead, decide_eq_true_eq]
  constructor
  · rintro ⟨query, hBit⟩
    by_cases hb : query.val.testBit bit.val = true
    · rw [ite_eq_left hb, decide_eq_true_eq] at hBit
      exact hBit ▸ hb
    · exact (Bool.false_ne_true ((ite_eq_right hb).symm.trans hBit)).elim
  · intro hb
    exact ⟨id, (ite_eq_left hb).trans (decide_eq_true rfl)⟩

/-- The physical exponent-to-key schedule has a polynomial-time directory on the exponent addresses
and expected bits. -/
theorem sturmPhysicalKeyDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q t c m : List Bool → ℕ} (hq : UnaryFn q) (ht : UnaryFn t) (hc : UnaryFn c)
      (hm : DirectoryNat m)
    {exponent : List Bool → ℕ → ℕ → ℕ} (hE : SturmExponentAddress exponent)
    {expected : List Bool → SturmExpectedExponent} (hX : SturmExpectedExponentDirectory expected) :
    LayerDirectory (fun x => sturmPhysicalKey (S x) (q x) (t x) (c x) (m x) (exponent x)
      (expected x)) := by
  let queries := DirectoryNat.twoPow ht
  let bits := (DirectoryNat.twoPow hq).mul queries
  have hMatch := sturmExponentMatchDirectory hS hq ht hc hm hE hX
  have hTerms : LayerDirectory (fun x => sturmKeyTermFrame
      (sturmExponentMatch (S x) (q x) (t x) (c x) (m x) (exponent x) (expected x)) (q x)
        (t x)) := by
    apply hMatch.routeInto (LayerDirectory.source (bits.mul queries))
    intro shape layer wire hs _ hw
    let Q := queries.comp hs
    let addr := hw.div Q
    let query := hw.mod Q
    exact .branch (query.testBit (addr.mod Q)) (.copy (((addr.div Q).mul Q).add query))
      (DirectoryGate.constant false)
  exact sturmWordDisjunctionDirectory hTerms ht bits
    (addr := fun x b j => b * 2 ^ t x + j)
    (fun hs hb hj => (hb.mul (queries.comp hs)).add hj)

end RelativizedClasses
