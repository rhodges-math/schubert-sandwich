import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.EvalDirectory
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Geometric.NumeratorFrames

/-! # A dense polynomial evaluated at all consecutive integer grid points -/

namespace RelativizedClasses

open Complexity
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The first word of block j is the constant j. Its remaining literals
read the same dense polynomial in every block. -/
def integerPolynomialGridRoute (q wire : ℕ) : AddressedGate :=
  let width := (polynomialEvalSchedule q).width
  let bit := wire % width
  if bit < 2 ^ q then .constant ((wire / width).testBit bit)
  else if bit < (polynomialEvalSchedule q).literalCount then .copy (bit - 2 ^ q)
  else .constant false

/-- Evaluate one modular coefficient prefix at every integer grid point in parallel. -/
abbrev integerPolynomialGrid (q : ℕ) : LayerSchedule :=
  (bitSource (2 ^ q * 2 ^ q)).routeInto ((polynomialEvalSchedule q).replicate (2 ^ q))
    (integerPolynomialGridRoute q)

private theorem integerPolynomialGrid_pack {q : ℕ} (p : (Word q)[X]) :
    (fun w : Fin ((polynomialEvalSchedule q).replicate (2 ^ q)).literalCount =>
      (integerPolynomialGridRoute q w.val).eval ((bitSource (2 ^ q * 2 ^ q)).contents
        (polynomialPrefixBits p) 0)) =
      (polynomialEvalSchedule q).packBlocks (fun j : Fin (2 ^ q) => polynomialEvalInputs
        (j.val : Word q) p) := by
  funext w
  let E := polynomialEvalSchedule q
  obtain ⟨j, bit, hw⟩ := exists_block_address w
  simp only [integerPolynomialGridRoute, hw, block_address_div j bit, block_address_mod j bit,
    LayerSchedule.packBlocks]
  by_cases hb : bit.val < E.literalCount
  · rw [dite_eq_left hb]
    by_cases hW : bit.val < 2 ^ q
    · rw [ite_eq_left hW, AddressedGate.eval, polynomialEvalInputs, dite_eq_left hW,
      modularBit_natCast]
    · have hl : bit.val < 2 ^ q + 2 ^ q * 2 ^ q := hb
      let i : Fin (2 ^ q * 2 ^ q) := ⟨bit.val - 2 ^ q, by omega⟩
      rw [ite_eq_right hW, ite_eq_left hb, AddressedGate.eval, polynomialEvalInputs,
        dite_eq_right hW]
      exact bitSource_contents (polynomialPrefixBits p) i
  · have hW : ¬ bit.val < 2 ^ q := fun h => hb (h.trans_le (Nat.le_add_right _ _))
    rw [dite_eq_right hb, ite_eq_right hW, ite_eq_right hb, AddressedGate.eval]

/-- Individual grid values are read in the low word of their evaluation blocks. -/
theorem integerPolynomialGrid_contents {q : ℕ} (hq : 0 < q) (p : (Word q)[X])
    (hp : p.natDegree < 2 ^ q) (j bit : Fin (2 ^ q)) :
    (integerPolynomialGrid q).contents (polynomialPrefixBits p) (integerPolynomialGrid q).depth
      (j.val * (polynomialEvalSchedule q).width + bit.val) =
      modularBit (p.eval (j.val : Word q)) bit := by
  let E := polynomialEvalSchedule q
  have hE : 2 ^ q ≤ E.width :=
    (wordSumSchedule q).resultCount_le.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) |>.trans
      (le_max_right _ _)
  let k : Fin E.width := bit.castLE hE
  rw [LayerSchedule.routeInto_contents, integerPolynomialGrid_pack]
  change (E.replicate (2 ^ q)).contents _ E.depth (j.val * E.width + k.val) = _
  rw [E.replicate_contents _ E.depth j k]
  exact polynomialEvalSchedule_eval hq p hp (j.val : Word q) bit

/-- The binary representation of the block number supplies its grid point. -/
theorem integerPolynomialGridDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => integerPolynomialGrid (q x)) := by
  let n := DirectoryNat.twoPow hq
  let E := polynomialEvalDirectory hq
  apply (LayerDirectory.source (n.mul n)).routeInto (E.replicate n)
  intro shape layer wire hs _ hw
  let width := E.width.comp hs
  let bit := hw.mod width
  let N := n.comp hs
  exact .branch (bit.lt N) (.test ((hw.div width).testBit bit))
    (.branch (bit.lt (E.literalCount.comp hs)) (.copy (bit.sub N)) (DirectoryGate.constant false))

end RelativizedClasses
