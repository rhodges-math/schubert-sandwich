import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.DegreeMask
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.MatrixWords

/-! # Both coefficient-degree masks on the common polynomial-pair input frame -/

namespace RelativizedClasses

open Complexity Polynomial
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The two degree scans get their own coefficient prefixes. -/
def pairDegreeMaskRoute (q wire : ℕ) : AddressedGate :=
  let S := parallelDegreeMask q
  let k := wire % S.width
  if k < S.literalCount then .copy (wire / S.width * S.literalCount + k) else .constant false

/-- Low bits in each block give the mask of the respective polynomial degree. -/
abbrev pairDegreeMaskSchedule (q : ℕ) : LayerSchedule :=
  let S := parallelDegreeMask q
  (bitSource (2 * (2 ^ q * 2 ^ q))).routeInto (S.replicate 2) (pairDegreeMaskRoute q)

private noncomputable def pairDegreePolynomialBits {q : ℕ} (p r : ℤ[X]) (row : Fin 2) :
    Fin (parallelDegreeMask q).literalCount → Bool :=
  polynomialPrefixBits ((if row.val = 0 then p else r).map (Int.castRingHom (Word q)))

private theorem pairDegreeMaskRoute_pack {q : ℕ} (p r : ℤ[X]) :
    let S := parallelDegreeMask q
    let T := bitSource (2 * (2 ^ q * 2 ^ q))
    (fun i : Fin (S.replicate 2).literalCount => (pairDegreeMaskRoute q i.val).eval
      (T.contents (remainderPairBits p r) 0)) =
      S.packBlocks (pairDegreePolynomialBits p r) := by
  intro S T
  funext i
  obtain ⟨row, bit, h⟩ := exists_block_address (show Fin (2 * S.width) from i)
  have hd : i.val / S.width = row.val := h ▸ block_address_div row bit
  have hm : i.val % S.width = bit.val := h ▸ block_address_mod row bit
  have e : S.literalCount = 2 ^ q * 2 ^ q := rfl
  change (if i.val % S.width < S.literalCount then .copy (i.val / S.width * S.literalCount +
    i.val % S.width)
    else AddressedGate.constant false).eval (T.contents (remainderPairBits p r) 0) = _
  rw [hd, hm]
  have hr : S.packBlocks (pairDegreePolynomialBits p r) i =
      if h : bit.val < S.literalCount then pairDegreePolynomialBits p r row ⟨bit.val,
        h⟩ else false := by
    have hi : i = ⟨row.val * S.width + bit.val, block_address_lt row bit⟩ := Fin.ext h
    rw [hi]
    simp only [LayerSchedule.packBlocks, block_address_div row bit, block_address_mod row bit]
  rw [hr]
  by_cases hb : bit.val < S.literalCount
  · rw [ite_eq_left hb, dite_eq_left hb, AddressedGate.eval]
    let a := polynomialPrefixBits (p.map (Int.castRingHom (Word q)))
    let b := polynomialPrefixBits (r.map (Int.castRingHom (Word q)))
    let k : Fin (2 ^ q * 2 ^ q) := ⟨bit.val, e ▸ hb⟩
    by_cases h0 : row.val = 0
    · rw [h0, zero_mul, zero_add, pairDegreePolynomialBits, ite_eq_left h0]
      exact bitSource_carryInputs_first a b k
    · have h1 : row.val = 1 := by have hd := row.isLt; omega
      rw [h1, one_mul, pairDegreePolynomialBits, ite_eq_right h0]
      exact bitSource_carryInputs_second a b k
  · rw [ite_eq_right hb, dite_eq_right hb, AddressedGate.eval]

/-- The first block tests the first polynomial and the second block tests the second. -/
theorem pairDegreeMaskSchedule_run {q : ℕ} (p r : ℤ[X]) (row : Fin 2) (i : Fin (2 ^ q)) :
    let S := pairDegreeMaskSchedule q
    let T := parallelDegreeMask q
    S.contents (remainderPairBits p r) S.depth (row.val * T.width + i.val) =
      T.circuit.eval (polynomialPrefixBits ((if row.val = 0 then p else r).map (Int.castRingHom
        (Word q)))) i := by
  intro S T
  rw [LayerSchedule.routeInto_contents, pairDegreeMaskRoute_pack]
  let k : Fin T.width := i.castLE T.resultCount_le
  change (T.replicate 2).contents (T.packBlocks (pairDegreePolynomialBits p r)) T.depth
    (row.val * T.width + k.val) = _
  rw [T.replicate_contents (pairDegreePolynomialBits p r) T.depth row k]
  exact (T.eval_eq_contents (pairDegreePolynomialBits p r row) i).symm

/-- A pair of independent degree scans needs only fixed-radix addresses. -/
theorem pairDegreeMaskDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => pairDegreeMaskSchedule (q x)) := by
  let n := DirectoryNat.twoPow hq
  let g := n.mul n
  let C := parallelDegreeMaskDirectory hq
  let two := DirectoryNat.constant 2
  apply (LayerDirectory.source (two.mul g)).routeInto (C.replicate two)
  intro shape layer wire hs _ hh
  let w := C.width.comp hs
  let l := C.literalCount.comp hs
  let k := hh.mod w
  exact .branch (k.lt l) (.copy (((hh.div w).mul l).add k)) (DirectoryGate.constant false)

end RelativizedClasses
