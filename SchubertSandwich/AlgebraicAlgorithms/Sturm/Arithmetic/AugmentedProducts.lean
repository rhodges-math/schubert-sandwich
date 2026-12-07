import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedNormalized
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Symbolic.Scaled

/-! # Parallel radix convolution with one scalar prefix per row slot -/

namespace RelativizedClasses

open Complexity PolynomialSystems
open scoped Polynomial

private abbrev PWidth (q : ℕ) := 2 ^ q * 2 ^ q
private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The last row of the arithmetic bank stores the accumulated denominator. -/
def sturmArithmeticSlot (q count k : ℕ) : ℕ :=
  if k < count then k else 2 ^ q - 1

/-- Each convolution receives one coefficient prefix and the appropriate scale. -/
def sturmRowProductGate (q count denominator numerator wire : ℕ) : AddressedGate :=
  let C := convolutionSeparated q
  let k := wire / C.width
  let bit := wire % C.width
  if bit < C.literalCount then
    sturmPrefixPairGate (PWidth q)
      (sturmArithmeticSlot q count k * (densePolynomialSumBank q q).width)
      (if k < count then numerator else denominator) bit
  else .constant false

/-- The gates loading the polynomial factors of a row product are computable in polynomial time. -/
theorem sturmRowProductGate_directory {q count denominator numerator wire : List Bool → ℕ}
    (hq : UnaryFn q) (hc : DirectoryNat count) (hd : DirectoryNat denominator)
    (hn : DirectoryNat numerator) (hi : DirectoryNat wire) :
    DirectoryGate (fun x => sturmRowProductGate (q x) (count x) (denominator x) (numerator x)
      (wire x)) := by
  let N := DirectoryNat.twoPow hq
  let C := convolutionSeparatedDirectory hq
  let k := hi.div C.width
  let bit := hi.mod C.width
  let D := (densePolynomialSumBankDirectory hq hq).width
  let num := DirectoryNat.branch (k.lt hc) k (N.sub (.constant 1))
  let scale := DirectoryNat.branch (k.lt hc) hn hd
  exact .branch (bit.lt C.literalCount) (sturmPrefixPairGate_directory (N.mul N) (num.mul
    D) scale bit)
    (.constant false)

private def sturmRowProductPack (q wire : ℕ) : AddressedGate :=
  .copy (wire / PWidth q * (convolutionSeparated q).width + wire % PWidth q)

private theorem sturmRowProductPack_directory {q wire : List Bool → ℕ} (hq : UnaryFn q)
    (hi : DirectoryNat wire) :
    DirectoryGate (fun x => sturmRowProductPack (q x) (wire x)) := by
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  exact .copy (((hi.div W).mul (convolutionSeparatedDirectory hq).width).add (hi.mod W))

/-- Compute the numerator and denominator coefficient products, then pack them
ahead of the designated side registers. -/
def sturmRowProducts (source : LayerSchedule) (q count denominator numerator keepAt keep : ℕ)
    : LayerSchedule :=
  let bank := (convolutionSeparated q).replicate (count + 1)
  let A := source.routeInto (bank.carryAlong keep)
    (bank.carryRoute (sturmRowProductGate q count denominator numerator) (fun wire => .copy
      (keepAt + wire)))
  sturmPackedOutput A (sturmPackedRowWidth q count) bank.width keep (sturmRowProductPack q)

/-- The row-product bank with a retained source slice has a polynomial-time directory. -/
theorem sturmRowProductsDirectory {source : List Bool → LayerSchedule}
    {q count denominator numerator keepAt keep : List Bool → ℕ}
    (hs : LayerDirectory source) (hq : UnaryFn q) (hc : DirectoryNat count)
    (hd : DirectoryNat denominator) (hn : DirectoryNat numerator) (ha : DirectoryNat keepAt)
      (hk : DirectoryNat keep) :
    LayerDirectory (fun x => sturmRowProducts (source x) (q x) (count x) (denominator x)
      (numerator x) (keepAt x) (keep x)) := by
  let N := DirectoryNat.twoPow hq
  let slots := hc.add (.constant 1)
  let bank := (convolutionSeparatedDirectory hq).replicate slots
  have hA := hs.routeCarryAlong bank hk
    (core := fun x => sturmRowProductGate (q x) (count x) (denominator x) (numerator x))
    (hold := fun x i => AddressedGate.copy (keepAt x + i))
    (fun hf _ hi => sturmRowProductGate_directory (hq.comp hf) (hc.comp hf) (hd.comp hf)
      (hn.comp hf) hi)
    (fun hf _ hi => .copy ((ha.comp hf).add hi))
  apply sturmPackedOutputDirectory hA (slots.mul (N.mul N)) bank.width hk
  intro shape layer wire hf _ hi
  exact sturmRowProductPack_directory (hq.comp hf) hi

/-- The registers after the result row contain the requested source slice with zero padding. -/
theorem sturmRowProducts_kept (source : LayerSchedule) (q count denominator numerator
    keepAt keep : ℕ)
    (input : Fin source.literalCount → Bool) (k : ℕ) :
    let S := sturmRowProducts source q count denominator numerator keepAt keep
    S.contents input S.depth (sturmPackedRowWidth q count + k) =
      if k < keep then source.contents input source.depth (keepAt + k) else false := by
  intro S
  let B := (convolutionSeparated q).replicate (count + 1)
  let route := sturmRowProductGate q count denominator numerator
  let held := fun i => AddressedGate.copy (keepAt + i)
  let A := source.routeInto (B.carryAlong keep) (B.carryRoute route held)
  calc
    _ = (if k < keep then A.contents input A.depth (B.width + k) else false) :=
      sturmPackedOutput_keep A (sturmPackedRowWidth q count) B.width keep (sturmRowProductPack
        q) input k
    _ = _ := by
      by_cases hk : k < keep
      · simp only [hk, ite_true]
        have h := congrFun (LayerSchedule.routeCarryAlong_contents source B keep route held input)
          (B.width + k)
        exact h.trans (B.carryAlong_retained _ _ le_rfl (⟨k, hk⟩ : Fin keep))
      · simp only [hk, ite_false]

private theorem sturmRowProductGate_pack {q count denominator numerator : ℕ} (read : ℕ → Bool)
    (p s : Fin (count + 1) → (Word q)[X])
    (hp : ∀ (k : Fin (count + 1)) (bit : Fin (PWidth q)),
      read (sturmArithmeticSlot q count k.val * (densePolynomialSumBank q q).width + bit.val) =
        polynomialPrefixBits (p k) bit)
    (hs : ∀ (k : Fin (count + 1)) (bit : Fin (PWidth q)),
      read ((if k.val < count then numerator else denominator) + bit.val) = polynomialPrefixBits
        (s k) bit) :
    let C := convolutionSeparated q
    (fun wire : Fin (C.replicate (count + 1)).literalCount =>
      (sturmRowProductGate q count denominator numerator wire.val).eval read) =
      C.packBlocks (fun k => carryInputs (polynomialPrefixBits (p k)) (polynomialPrefixBits
        (s k))) := by
  intro C
  funext wire
  obtain ⟨k, bit, hw⟩ := exists_block_address (show Fin ((count + 1) * C.width) from wire)
  change (if wire.val % C.width < C.literalCount then
      sturmPrefixPairGate (PWidth q)
        (sturmArithmeticSlot q count (wire.val / C.width) * (densePolynomialSumBank q q).width)
        (if wire.val / C.width < count then numerator else denominator) (wire.val % C.width)
      else AddressedGate.constant false).eval read = _
  simp only [LayerSchedule.packBlocks, hw, block_address_div k bit, block_address_mod k bit]
  by_cases hx : bit.val < C.literalCount
  · rw [ite_eq_left hx, dite_eq_left hx]
    exact congrFun (sturmPrefixPairGate_pack read _ _ (hp k) (hs k)) (⟨bit.val, hx⟩ : Fin
      C.literalCount)
  · rw [ite_eq_right hx, dite_eq_right hx, AddressedGate.eval]

/-- Each coefficient block of the row-product bank gives the exact modular product of its two input
polynomials. -/
theorem sturmRowProducts_read {source : LayerSchedule} {q count denominator numerator
    keepAt keep : ℕ}
    (input : Fin source.literalCount → Bool) (p s : Fin (count + 1) → (Word q)[X])
    (hp : ∀ (k : Fin (count + 1)) (bit : Fin (PWidth q)),
      source.contents input source.depth
        (sturmArithmeticSlot q count k.val * (densePolynomialSumBank q q).width + bit.val) =
        polynomialPrefixBits (p k) bit)
    (hs : ∀ (k : Fin (count + 1)) (bit : Fin (PWidth q)),
      source.contents input source.depth ((if k.val < count then numerator else denominator)
        + bit.val) =
        polynomialPrefixBits (s k) bit)
    (k : Fin (count + 1)) (bit : Fin (PWidth q)) :
    let S := sturmRowProducts source q count denominator numerator keepAt keep
    S.contents input S.depth (k.val * PWidth q + bit.val) = polynomialPrefixBits (p k * s
      k) bit := by
  intro S
  let C := convolutionSeparated q
  let B := C.replicate (count + 1)
  let route := sturmRowProductGate q count denominator numerator
  let held := fun i => AddressedGate.copy (keepAt + i)
  let A := source.routeInto (B.carryAlong keep) (B.carryRoute route held)
  let wire : Fin (sturmPackedRowWidth q count) := ⟨k.val * PWidth q + bit.val,
    block_address_lt k bit⟩
  let pos := bit.castLE C.resultCount_le
  let addr := k.val * C.width + pos.val
  let loaded := fun i : Fin B.literalCount => (route i.val).eval (source.contents input
    source.depth)
  let retained := fun i : Fin keep => (held i.val).eval (source.contents input source.depth)
  have haddr : addr < B.width := block_address_lt k pos
  calc
    _ = A.contents input A.depth addr := by
      have hGate : (sturmRowProductPack q wire.val).eval (A.contents input A.depth) = A.contents
        input A.depth addr := by
        simp only [sturmRowProductPack, wire, addr, pos, C, Fin.val_castLE, block_address_div k bit,
          block_address_mod k bit, AddressedGate.eval]
      exact (sturmPackedOutput_read A (sturmPackedRowWidth q count) B.width keep
        (sturmRowProductPack q) input wire).trans hGate
    _ = (B.carryAlong keep).contents (B.carryInputs loaded retained) B.depth addr :=
      congrFun (LayerSchedule.routeCarryAlong_contents source B keep route held input) addr
    _ = B.contents loaded B.depth addr := B.carryAlong_core loaded retained haddr
    _ = C.contents (carryInputs (polynomialPrefixBits (p k)) (polynomialPrefixBits (s k)))
      C.depth bit.val := by
      have hr : loaded = C.packBlocks (fun i => carryInputs (polynomialPrefixBits (p i))
        (polynomialPrefixBits (s i))) :=
        sturmRowProductGate_pack _ p s hp hs
      rw [hr]
      exact C.replicate_contents _ C.depth k pos
    _ = _ := by
      rw [← LayerSchedule.eval_eq_contents]
      exact convolutionSeparated_eval (p k) (s k) bit

end RelativizedClasses
