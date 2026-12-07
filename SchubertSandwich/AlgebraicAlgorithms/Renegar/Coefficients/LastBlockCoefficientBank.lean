import SchubertSandwich.AlgebraicAlgorithms.Algebra.Readout.LastBlockRadixRead
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.LiftBank.Prefix
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.CoefficientPrefixRouting

/-! # Reorder an atom coefficient bank before sampling the final block -/

namespace RelativizedClasses

open Complexity PolynomialSystems MvPolynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The atom and bit positions are preserved, with the last fiber moved to the low radix digits. -/
def lastBlockCoefficientGate (q B a k wire : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let W := N * N
  let slot := wire % W / N
  if slot < B ^ (k + (a + 1)) then
    .copy (wire / W * W + (lastBlockSourceAddress B a k slot * N + wire % N))
  else .constant false

/-- Each reordered coefficient bank is formed with one routing layer. -/
abbrev lastBlockCoefficientBank (S : LayerSchedule) (q B a k atoms : ℕ) : LayerSchedule :=
  S.routeInto (bitSource (atoms * (2 ^ q * 2 ^ q))) (lastBlockCoefficientGate q B a k)

/-- A coefficient wire address determines its last-block routing gate. -/
theorem lastBlockCoefficientGate_directory {q B a k wire : List Bool → ℕ}
    (hq : UnaryFn q) (hB : DirectoryNat B) (ha : UnaryFn a) (hk : UnaryFn k) (hw : DirectoryNat
      wire) :
    DirectoryGate (fun x => lastBlockCoefficientGate (q x) (B x) (a x) (k x) (wire x)) := by
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  let slot := (hw.mod W).div N
  let L := hB.powUnary hk
  let R := hB.powUnary ha
  let high := slot.div L
  let original := (high.mod R).add (R.mul ((slot.mod L).add (L.mul (high.div R))))
  exact .branch (slot.lt (hB.powUnary (hk.add (ha.add (.const 1)))))
    (.copy (((hw.div W).mul W).add ((original.mul N).add (hw.mod N)))) (.constant false)

/-- The input directory and block dimensions determine the last-block coefficient bank directory. -/
theorem lastBlockCoefficientBank_directory {S : List Bool → LayerSchedule} {q B a k atoms
    : List Bool → ℕ}
    (hS : LayerDirectory S) (hq : UnaryFn q) (hB : DirectoryNat B)
    (ha : UnaryFn a) (hk : UnaryFn k) (hm : DirectoryNat atoms) :
    LayerDirectory (fun x => lastBlockCoefficientBank (S x) (q x) (B x) (a x) (k x) (atoms x)) := by
  let N := DirectoryNat.twoPow hq
  apply hS.routeInto (LayerDirectory.source (hm.mul (N.mul N)))
  intro shape layer wire hshape _ hw
  exact lastBlockCoefficientGate_directory (hq.comp hshape) (hB.comp hshape) (ha.comp hshape)
    (hk.comp hshape) hw

/-- The routed bank represents the fiber-first polynomial at every word, including padding. -/
theorem lastBlockCoefficientBank_read {q B a k atoms : ℕ} (hB : 1 < B) (hCap : B ^ (k +
    (a + 1)) ≤ 2 ^ q)
    (S : LayerSchedule) (input : Fin S.literalCount → Bool) (p : Fin atoms → MvPolynomial (Fin
      (a + k + 1)) ℤ)
    (hp : ∀ i, (p i).totalDegree < B)
    (hBank : SamplingLiftCoefficientReader q (S.contents input S.depth) (fun i => radixPolynomial B
      (p i))) :
    let T := lastBlockCoefficientBank S q B a k atoms
    SamplingLiftCoefficientReader q (T.contents input T.depth)
      (fun i => radixPolynomial B (rename (lastBlockFiberOrder a k) (p i))) := by
  intro T row j bit
  let N := 2 ^ q
  let W := N * N
  let X := bitSource (atoms * W)
  let localIndex : Fin W := ⟨j.val * N + bit.val, block_address_lt j bit⟩
  let wire : Fin (atoms * W) := ⟨row.val * W + localIndex.val, block_address_lt row localIndex⟩
  let P := rename (lastBlockFiberOrder a k) (p row)
  change (S.routeInto X (lastBlockCoefficientGate q B a k)).contents input _ wire.val =
    modularBit ((radixPolynomial B P).coeff j.val : Word q) bit
  rw [LayerSchedule.routeInto_contents, bitSource_contents _ wire]
  have hj : wire.val % W / N = j.val := by
    change (row.val * W + localIndex.val) % W / N = _
    rw [block_address_mod row localIndex]
    exact block_address_div j bit
  have hRow : wire.val / W = row.val := block_address_div row localIndex
  have hBit : wire.val % N = bit.val := by
    change (row.val * (N * N) + (j.val * N + bit.val)) % N = _
    rw [← Nat.mul_assoc row.val, ← Nat.add_assoc, ← Nat.add_mul, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt bit.isLt]
  change (if wire.val % W / N < B ^ (k + (a + 1)) then
      AddressedGate.copy (wire.val / W * W + (lastBlockSourceAddress B a k (wire.val % W / N) * N
        + wire.val % N))
    else .constant false).eval _ = _
  rw [hj, hRow, hBit]
  by_cases h : j.val < B ^ (k + (a + 1))
  · rw [ite_eq_left h, AddressedGate.eval]
    let f := exponentAtAddress (n := k + (a + 1)) B j.val
    have hf : ∀ i, f i < B := exponentAtAddress_lt (by omega) _
    have hj' : radixExponent B f = j.val :=
      radixExponent_exponentAtAddress hB (⟨j.val, h⟩ : Fin (B ^ (k + (a + 1))))
    let L := lastBlockFiberOrder a k
    let D := Finsupp.equivCongrLeft (M := ℕ) L
    let e := D.symm f
    have he : ∀ i, e i < B := fun i => hf (L i)
    have hmap : e.mapDomain L = f := by
      rw [← Finsupp.equivMapDomain_eq_mapDomain]
      exact D.apply_symm_apply f
    have haddr : lastBlockSourceAddress B a k j.val < 2 ^ q := by
      rw [← hj', ← hmap, lastBlockSourceAddress_radixExponent hB e he]
      exact (radixExponent_lt hB e he).trans_le
        ((show B ^ (a + k + 1) = B ^ (k + (a + 1)) by
          exact congrArg (B ^ ·) (by omega)).le.trans hCap)
    have hs := hBank row ⟨lastBlockSourceAddress B a k j.val, haddr⟩ bit
    change _ = modularBit ((radixPolynomial B (p row)).coeff (lastBlockSourceAddress B a k j.val)
      : Word q) bit at hs
    exact hs.trans (congrArg (fun z : ℤ => modularBit (z : Word q) bit)
      (hj' ▸ coeff_radixPolynomial_lastBlock hB (p row) (hp row) f hf).symm)
  · rw [ite_eq_right h, AddressedGate.eval]
    have hP : P.totalDegree < B := (totalDegree_rename_le _ _).trans_lt (hp row)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_radixPolynomial_lt B hB P hP).trans_le (Nat.le_of_not_gt h))]
    simp only [Int.cast_zero, modularBit, ZMod.val_zero, Nat.zero_testBit]

end RelativizedClasses
