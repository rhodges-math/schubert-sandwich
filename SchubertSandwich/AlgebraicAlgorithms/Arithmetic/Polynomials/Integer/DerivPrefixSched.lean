import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Integer.DerivLeafBounds
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Integer.DerivLeafSchedule
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.GcdTreeSchedule

/-! # Simultaneously evaluate all indexed derivative leaves, then reduce their common factors -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Each addressed leaf either computes its derivative or uses order zero. -/
abbrev derivativePrefixLeafArm (q size k slot : ℕ) : LayerSchedule :=
  derivativeLeafSchedule q size (if slot < k then slot else 0)

/-- Evaluate the derivative leaves in their original index order. -/
abbrev derivativePrefixLeafBank (q size k depth : ℕ) : LayerSchedule :=
  broadcastFamily (derivativePrefixLeafArm q size k) (2 ^ depth)

/-- Move each active leaf into the first register prefix of its reduction block. -/
def derivativePrefixTreeLoad (q size k wire : ℕ) : AddressedGate :=
  let S := integerGcdSchedule q size
  let L := derivativePrefixLeafArm q size k 0
  let j := wire / S.width
  let i := wire % S.width
  if i < 2 ^ q * 2 ^ q then .copy (j * L.width + i) else .constant false

/-- The whole reduction runs at a fixed padded depth for every derivative prefix. -/
abbrev integerDerivativePrefixSchedule (q size k depth : ℕ) : LayerSchedule :=
  (derivativePrefixLeafBank q size k depth).routeInto (integerGcdTreeSchedule q size depth)
    (derivativePrefixTreeLoad q size k)

private theorem derivativeLeaf_dimensions (q size k j : ℕ) :
    (derivativePrefixLeafArm q size k j).literalCount = 2 ^ q * 2 ^ q ∧
      (derivativePrefixLeafArm q size k j).depth = (derivativePrefixLeafArm q size k 0).depth ∧
      (derivativePrefixLeafArm q size k j).width = (derivativePrefixLeafArm q size k 0).width :=
  ⟨rfl, rfl, rfl⟩

private theorem derivativePrefixLeafBank_contents {q size bits degree k t : ℕ}
    (hq : 0 < q) (hs : size + 1 ≤ 2 ^ q) (hdeg : degree + degree ≤ size)
    (hd : degree < 2 ^ q)
    (hw : bits + degree * degree + 1 < 2 ^ q)
    (hdet : remainderDeterminantBits size (bits + degree * degree) + 1 < 2 ^ q)
    (p : ℤ[X]) (hp : p ≠ 0) (hk : k ≤ p.natDegree)
    (hpdeg : p.natDegree ≤ degree) (hpBits : ∀ i, |p.coeff i| ≤ (2 : ℤ) ^ bits)
    (arm : Fin (2 ^ t)) (coeff bit : Fin (2 ^ q)) :
    let B := derivativePrefixLeafBank q size k t
    let L := derivativePrefixLeafArm q size k 0
    let input := polynomialPrefixBits (p.map (Int.castRingHom (Word q)))
    B.contents input B.depth (arm.val * L.width + (polynomialPrefixAddress coeff bit).val) =
      modularBit ((integerDerivativePrefixLeaf p k size arm.val).coeff coeff.val : Word q) bit := by
  intro B L input
  let family := derivativePrefixLeafArm q size k
  let order := if arm.val < k then arm.val else 0
  let S := family arm.val
  let i := polynomialPrefixAddress coeff bit
  let j := i.castLE L.resultCount_le
  have hL (j : Fin (2 ^ t)) : (family j.val).literalCount = (family 0).literalCount :=
    (derivativeLeaf_dimensions q size k j.val).1.trans (derivativeLeaf_dimensions q size k 0).1.symm
  have hW (j : Fin (2 ^ t)) : (family j.val).width = (family 0).width :=
    (derivativeLeaf_dimensions q size k j.val).2.2
  have hD (j : Fin (2 ^ t)) : (family j.val).depth = (family 0).depth :=
    (derivativeLeaf_dimensions q size k j.val).2.1
  have hargs : input ∘ Fin.cast (hL arm) = input := by funext i; rfl
  have horder : order ≤ p.natDegree := by unfold order; split <;> omega
  have run := broadcastFamily_contents (family := family) (blocks := 2 ^ t) hL hW hD input arm j
  rw [hargs] at run
  have e := run.trans (congrArg (fun step => S.contents input step j.val) (hD arm).symm)
  have read : B.contents input B.depth (arm.val * L.width + i.val) = S.contents input S.depth
    i.val := e
  change B.contents input B.depth (arm.val * L.width + i.val) = _
  rw [read, ← S.eval_eq_contents input i]
  change (derivativeLeafSchedule q size order).circuit.eval input (polynomialPrefixAddress
    coeff bit) = _
  rw [derivativeLeafSchedule_eval hq hs hdeg (horder.trans hpdeg) hd hw hdet p hp horder
    hpdeg hpBits,
    integerDerivativePrefixLeaf_order_zero]

/-- The first stage descriptor reads the source order without expanding the padded sequence. -/
theorem derivativePrefixLeafBankDirectory {q size k t : List Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat size) (hk : DirectoryNat k) (ht : UnaryFn t) :
    LayerDirectory (fun x => derivativePrefixLeafBank (q x) (size x) (k x) (t x)) := by
  refine broadcastFamilyDirectory (family := fun x i => derivativePrefixLeafArm (q x)
    (size x) (k x) i)
    (DirectoryNat.twoPow ht) (derivativeLeafDirectory hq hs
      (DirectoryNat.branch ((DirectoryNat.constant 0).lt hk) (DirectoryNat.constant 0)
        (DirectoryNat.constant 0))) ?_
  intro shape block layer wire hf hj hl hw
  let d := DirectoryNat.branch (hj.lt (hk.comp hf)) hj (DirectoryNat.constant 0)
  exact (derivativeLeafDirectory (hq.comp hf) (hs.comp hf) d).router id_mem_FP hl hw

/-- The prefix-bank input routing uses only fixed quotient and remainder offsets. -/
theorem integerDerivativePrefixDirectory {q size k t : List Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat size) (hk : DirectoryNat k) (ht : UnaryFn t) :
    LayerDirectory (fun x => integerDerivativePrefixSchedule (q x) (size x) (k x) (t x)) := by
  let n := DirectoryNat.twoPow hq
  let S := integerGcdDirectory hq hs
  let c := DirectoryNat.constant 0
  let L := derivativeLeafDirectory hq hs (DirectoryNat.branch (c.lt hk) c c)
  apply (derivativePrefixLeafBankDirectory hq hs hk ht).routeInto (integerGcdTreeDirectory hq hs ht)
  intro shape layer wire hf _ hw
  let width := S.width.comp hf
  let b := n.comp hf
  let i := hw.mod width
  exact .branch (i.lt (b.mul b)) (.copy (((hw.div width).mul (L.width.comp hf)).add i))
    (DirectoryGate.constant false)


/-- The exact reciprocal-free prefix schedule produces the balanced integer common factor. -/
theorem integerDerivativePrefixSchedule_eval {q size bits degree k t : ℕ}
    (hq : 0 < q) (hs : size + 1 ≤ 2 ^ q) (hdeg : degree + degree ≤ size)
    (hd : degree < 2 ^ q)
    (hw : bits + degree * degree + 1 < 2 ^ q)
    (hdet : remainderDeterminantBits size (bits + degree * degree) + 1 < 2 ^ q)
    (htree : gcdTreeRegisterBits size (remainderNumeratorBits size (bits + degree * degree))
      t + 1 < 2 ^ q)
    (p : ℤ[X]) (hp : p ≠ 0) (hk : k ≤ p.natDegree)
    (hpdeg : p.natDegree ≤ degree) (hpBits : ∀ i, |p.coeff i| ≤ (2 : ℤ) ^ bits)
    (i : Fin (2 ^ q * 2 ^ q)) :
    (integerDerivativePrefixSchedule q size k t).circuit.eval
        (polynomialPrefixBits (p.map (Int.castRingHom (Word q)))) i =
      polynomialPrefixBits ((integerGcdTree size (integerDerivativePrefixLeaf p k size) t 0).map
        (Int.castRingHom (Word q))) i := by
  let B := derivativePrefixLeafBank q size k t
  let S := integerGcdSchedule q size
  let L := derivativePrefixLeafArm q size k 0
  let n := 2 ^ q
  let gmap := Int.castRingHom (Word q)
  let input := polynomialPrefixBits (p.map gmap)
  let values := integerDerivativePrefixLeaf p k size
  have load : (fun w : Fin (2 ^ t * S.width) =>
      (derivativePrefixTreeLoad q size k w.val).eval (B.contents input B.depth)) =
        integerGcdTreeInputs values := by
    funext w
    obtain ⟨slot, bit, e⟩ := exists_block_address w
    have hd' : w.val / S.width = slot.val := e ▸ block_address_div slot bit
    have hm : w.val % S.width = bit.val := e ▸ block_address_mod slot bit
    have h : w = ⟨slot.val * S.width + bit.val, block_address_lt slot bit⟩ := Fin.ext e
    have route : derivativePrefixTreeLoad q size k w.val =
        if bit.val < n*n then .copy (slot.val * L.width + bit.val) else AddressedGate.constant
          false := by
      change (if w.val % S.width < n*n then .copy (w.val / S.width * L.width + w.val % S.width)
        else AddressedGate.constant false) = _
      rw [hd', hm]
    rw [route, h]
    change _ = S.packBlocks
      (fun j : Fin (2 ^ t) => binaryBitInputs (s := S) rfl
        (polynomialPrefixBits ((values j.val).map gmap)) (polynomialPrefixBits
          ((0 : ℤ[X]).map gmap)))
      ⟨slot.val * S.width + bit.val, block_address_lt slot bit⟩
    simp only [LayerSchedule.packBlocks, block_address_div slot bit, block_address_mod slot bit]
    by_cases hb : bit.val < n*n
    · have hl : bit.val < S.literalCount := by change bit.val < 2 * (n*n); omega
      rw [ite_eq_left hb, dite_eq_left hl, AddressedGate.eval]
      simp only [binaryBitInputs, carryInputs, Fin.val_cast]
      rw [dite_eq_left (show bit.val < 2 ^ q * 2 ^ q from hb)]
      let k : Fin (n*n) := ⟨bit.val, hb⟩
      obtain ⟨a, b, e⟩ := exists_block_address k
      have ek : k = polynomialPrefixAddress a b := Fin.ext e
      change B.contents input B.depth (slot.val * L.width + k.val) =
        polynomialPrefixBits ((values slot.val).map gmap) k
      rw [ek, derivativePrefixLeafBank_contents hq hs hdeg hd hw hdet p hp hk hpdeg hpBits,
        polynomialPrefixBits_at, coeff_map]
      rfl
    · rw [ite_eq_right hb, AddressedGate.eval]
      by_cases hl : bit.val < S.literalCount
      · rw [dite_eq_left hl]
        simp only [binaryBitInputs, carryInputs, Fin.val_cast, Polynomial.map_zero]
        rw [dite_eq_right (show ¬ bit.val < 2 ^ q * 2 ^ q from hb)]
        let k : Fin (n*n) := ⟨bit.val - n*n, by change bit.val < 2*(n*n) at hl; omega⟩
        obtain ⟨a, b, e⟩ := exists_block_address k
        have ek : k = polynomialPrefixAddress a b := Fin.ext e
        change false = polynomialPrefixBits (0 : (Word q)[X]) k
        rw [ek, polynomialPrefixBits_at, coeff_zero]
        simp only [modularBit, ZMod.val_zero, Nat.zero_testBit]
      · rw [dite_eq_right hl]
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, load,
    ← LayerSchedule.eval_eq_contents]
  exact integerGcdTreeSchedule_eval hq hs hdeg htree values
    (fun j => (integerDerivativePrefixLeaf_bounds hp hdeg hpdeg hpBits k j hk).1)
    (fun j => (integerDerivativePrefixLeaf_bounds hp hdeg hpdeg hpBits k j hk).2.1)
    (fun j => (integerDerivativePrefixLeaf_bounds hp hdeg hpdeg hpBits k j hk).2.2) i

end RelativizedClasses
