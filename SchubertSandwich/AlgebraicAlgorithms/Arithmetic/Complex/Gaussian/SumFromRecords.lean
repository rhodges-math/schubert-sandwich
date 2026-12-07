import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionRecords
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionSum

/-! # Sum a contiguous bank of Gaussian fraction records -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Send the real and imaginary numerators to the two denominator-clearing lanes. -/
def gaussianSumFromRecordsRoute (q t wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let W := (fractionSumSchedule q t).width
  let i := wire % W
  let pair := i % (2 * n)
  if i < 2 ^ t * (2 * n) then
    let row := if pair < n then wire / W else 2
    .copy (i / (2 * n) * (3 * n) + (row * n + pair % n))
  else .constant false

/-- The two coordinate sums are formed independently over the same denominators. -/
abbrev gaussianSumFromRecordsFrame (q t : ℕ) : LayerSchedule :=
  (bitSource (2 ^ t * (3 * 2 ^ q))).routeInto (gaussianFractionSumSchedule q t)
    (gaussianSumFromRecordsRoute q t)

/-- Gather the sum's primary denominator together with both numerator coordinates. -/
def gaussianSumFromRecordsGather (q t wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let row := wire / n
  let bit := wire % n
  if row = 0 then .copy bit
  else if row = 1 then .copy ((fractionSumSchedule q t).width + bit)
  else .copy (n + bit)

/-- The sum receives padded contiguous inputs and returns a single contiguous record. -/
abbrev gaussianSumFromRecords (q t : ℕ) : LayerSchedule :=
  (gaussianSumFromRecordsFrame q t).routeInto (bitSource (3 * 2 ^ q)) (gaussianSumFromRecordsGather
    q t)

private theorem gaussianSumFromRecordsRoute_load {q t : ℕ} (args : Fin (2 ^ t) → GaussianFraction) :
    let F := gaussianFractionSumSchedule q t
    let S := bitSource (2 ^ t * (3 * 2 ^ q))
    (fun i : Fin F.literalCount => (gaussianSumFromRecordsRoute q t i.val).eval
      (S.contents (gaussianFractionRecordsBits args) 0)) = gaussianFractionSumInputs args := by
  intro F S
  funext wire
  let n := 2 ^ q
  let A := fractionSumSchedule q t
  obtain ⟨axis, localBit, hw⟩ := exists_block_address (show Fin (2 * A.width) from wire)
  change (if wire.val % A.width < 2 ^ t * (2 * n) then
      AddressedGate.copy (wire.val % A.width / (2 * n) * (3 * n) +
        ((if wire.val % A.width % (2 * n) < n then wire.val / A.width else 2) * n +
          wire.val % A.width % (2 * n) % n)) else .constant false).eval
      (S.contents (gaussianFractionRecordsBits args) 0) = _
  rw [show wire.val = axis.val * A.width + localBit.val from hw, block_address_div axis localBit,
    block_address_mod axis localBit]
  have hargs : gaussianFractionSumInputs (q := q) args wire =
      if h : localBit.val < 2 ^ t * (2 * n) then
        fractionRowInputs
          (fun j => (↑(if axis.val = 1 then (args j).imag else (args j).real) : Word q))
          (fun j => (args j).denominator) ⟨localBit.val, h⟩
      else false := by
    have hi : wire = ⟨axis.val * A.width + localBit.val, block_address_lt axis localBit⟩ :=
      Fin.ext hw
    rw [hi]
    exact gaussianFractionSumInputs_at args axis localBit
  rw [hargs]
  by_cases h : localBit.val < 2 ^ t * (2 * n)
  · rw [ite_eq_left h, dite_eq_left h]
    let p : Fin (2 ^ t * (2 * n)) := ⟨localBit.val, h⟩
    obtain ⟨slot, j, he⟩ := exists_block_address p
    have hd : localBit.val / (2 * n) = slot.val := by
      change p.val / (2 * n) = _
      rw [he, block_address_div slot j]
    have hm : localBit.val % (2 * n) = j.val := by
      change p.val % (2 * n) = _
      rw [he, block_address_mod slot j]
    rw [hd, hm]
    let u := fun j => (↑(if axis.val = 1 then (args j).imag else (args j).real) : Word q)
    let v := fun j => ((args j).denominator : Word q)
    have hread := fractionRowSource_read (q := q) u v slot j
    change (fractionRowSource q t).contents (fractionRowInputs u v) 0 (slot.val * (2 * n) + j.val)
      = _ at hread
    rw [← he, bitSource_contents (fractionRowInputs u v) p] at hread
    change _ = fractionRowInputs u v p
    rw [hread]
    by_cases hj : j.val < n
    · rw [ite_eq_left hj, AddressedGate.eval, carryInputs, dite_eq_left hj, Nat.mod_eq_of_lt hj]
      let bit : Fin n := ⟨j.val, hj⟩
      have haxis : axis.val = 0 ∨ axis.val = 1 := by have h := axis.isLt; omega
      rcases haxis with e | e
      · have hu : u slot = ((args slot).real : Word q) := by simp [u, e]
        rw [e, hu]
        exact gaussianFractionRecordsBits_at args slot (0 : Fin 3) bit
      · have hu : u slot = ((args slot).imag : Word q) := by simp [u, e]
        rw [e, hu]
        exact gaussianFractionRecordsBits_at args slot (1 : Fin 3) bit
    · rw [ite_eq_right hj, AddressedGate.eval, carryInputs, dite_eq_right hj]
      have hjn : j.val < 2 * n := j.isLt
      let bit : Fin n := ⟨j.val - n, by omega⟩
      have heq : j.val % n = bit.val := by
        conv_lhs => rw [show j.val = n + (j.val - n) by omega]
        exact (Nat.add_mod_left _ _).trans (Nat.mod_eq_of_lt bit.isLt)
      rw [heq]
      have hr := gaussianFractionRecordsBits_at args slot (2 : Fin 3) bit
      change S.contents (gaussianFractionRecordsBits args) 0
        (slot.val * (3 * n) + (2 * n + bit.val)) =
          modularBit (((args slot).denominator : ℤ) : Word q) bit at hr
      rw [Int.cast_natCast] at hr
      exact hr
  · rw [ite_eq_right h, dite_eq_right h, AddressedGate.eval]

/-- The real and imaginary numerator streams and common denominator are preserved exactly. -/
theorem gaussianSumFromRecords_eval {q t : ℕ} (ht : t ≤ q) (args : Fin (2 ^ t) → GaussianFraction)
    (i : Fin (3 * 2 ^ q)) :
    (gaussianSumFromRecords q t).circuit.eval (gaussianFractionRecordsBits args) i =
      gaussianFractionRecordBits (GaussianFraction.sumBank args) i := by
  obtain ⟨row, bit, he⟩ := exists_block_address i
  have hi : i = ⟨row.val * 2 ^ q + bit.val, block_address_lt row bit⟩ := Fin.ext he
  rw [hi, gaussianFractionRecordBits_at, LayerSchedule.eval_eq_contents,
    LayerSchedule.routeInto_contents, bitSource_contents]
  simp only [gaussianSumFromRecordsGather, block_address_div row bit, block_address_mod row bit]
  let F := gaussianSumFromRecordsFrame q t
  let A := gaussianFractionSumSchedule q t
  let src := gaussianFractionRecordsBits (q := q) args
  have hrun : F.contents src F.depth = A.contents (gaussianFractionSumInputs args) A.depth := by
    rw [LayerSchedule.routeInto_contents, gaussianSumFromRecordsRoute_load]
  change (if row.val = 0 then AddressedGate.copy bit.val else if row.val = 1 then
    .copy ((fractionSumSchedule q t).width + bit.val) else .copy (2 ^ q + bit.val)).eval
    (F.contents src F.depth) = _
  rw [hrun]
  fin_cases row
  · change A.contents (gaussianFractionSumInputs args) A.depth bit.val =
      modularBit ((GaussianFraction.sumBank args).real : Word q) bit
    let W := (fractionSumSchedule q t).width
    have h := gaussianFractionSumSchedule_numerator ht args false bit
    change A.contents (gaussianFractionSumInputs args) A.depth (0 * W + bit.val) =
      modularBit ((GaussianFraction.sumBank args).real : Word q) bit at h
    have e : bit.val = 0 * W + bit.val := by rw [zero_mul, zero_add]
    exact (congrArg (A.contents (gaussianFractionSumInputs args) A.depth) e).trans h
  · change A.contents (gaussianFractionSumInputs args) A.depth ((fractionSumSchedule q t).width
    + bit.val) =
      modularBit ((GaussianFraction.sumBank args).imag : Word q) bit
    simpa only [Bool.toNat_true, one_mul, fractionSumInputNumerator, ite_true] using
      gaussianFractionSumSchedule_numerator ht args true bit
  · change A.contents (gaussianFractionSumInputs args) A.depth (2 ^ q + bit.val) =
      modularBit (↑((GaussianFraction.sumBank args).denominator : ℤ) : Word q) bit
    rw [Int.cast_natCast]
    exact gaussianFractionSumSchedule_denominator ht args bit

/-- The record transposition uses just compact quotient and remainder addresses. -/
theorem gaussianSumFromRecordsDirectory {q t : List Bool → ℕ} (hq : UnaryFn q) (ht : UnaryFn t) :
    LayerDirectory (fun x => gaussianSumFromRecords (q x) (t x)) := by
  let n := DirectoryNat.twoPow hq
  let count := DirectoryNat.twoPow ht
  let c := DirectoryNat.constant
  let G := gaussianFractionSumDirectory hq ht
  let A := fractionSumDirectory hq ht
  let W := (c 3).mul n
  have F : LayerDirectory (fun x => gaussianSumFromRecordsFrame (q x) (t x)) := by
    apply (LayerDirectory.source (count.mul W)).routeInto G
    intro shape layer wire hs _ hw
    let w := n.comp hs
    let sw := A.width.comp hs
    let p := (c 2).mul w
    let i := hw.mod sw
    let j := i.mod p
    let row := DirectoryNat.branch (j.lt w) (hw.div sw) (c 2)
    let slot := i.div p
    exact .branch (i.lt ((count.comp hs).mul p))
      (.copy ((slot.mul (W.comp hs)).add ((row.mul w).add (j.mod w))))
      (DirectoryGate.constant false)
  apply F.routeInto (LayerDirectory.source W)
  intro shape layer wire hs _ hw
  let w := n.comp hs
  let b := hw.mod w
  let slot := hw.div w
  exact .branch (slot.eq (c 0)) (.copy b)
    (.branch (slot.eq (c 1)) (.copy ((A.width.comp hs).add b)) (.copy (w.add b)))

end RelativizedClasses
