import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.MatrixWords
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.BroadcastFamily

/-! # Simultaneous denominator and Cramer determinant words -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The final arm reserves the original matrix, regardless of its active degree. -/
abbrev remainderDeterminantArms (q size pDegree rDegree degree : ℕ) : LayerSchedule :=
  broadcastFamily (remainderDeterminantSchedule q size pDegree rDegree degree) (2 ^ q + 1)

/-- Carry the original coefficients beside the determinant words for the final dot products. -/
abbrev remainderDeterminantBank (q size pDegree rDegree degree : ℕ) : LayerSchedule :=
  let L := 2 * (2 ^ q * 2 ^ q)
  let A := remainderDeterminantArms q size pDegree rDegree degree
  (bitSource L).routeInto (A.carryAlong L) (A.carryRoute AddressedGate.copy AddressedGate.copy)

/-- All determinant bits and both retained coefficient arrays use the declared offsets. -/
theorem remainderDeterminantBank_contents {q size : ℕ} (hsize : size + 1 ≤ 2 ^ q)
    (p r : ℤ[X]) (degree : ℕ) (ha : r.natDegree + p.natDegree ≤ size)
    (hj : degree ≤ p.natDegree) (hk : degree ≤ r.natDegree) :
    let active := (r.natDegree - degree) + (p.natDegree - degree)
    let S := remainderDeterminantSchedule q size p.natDegree r.natDegree degree 0
    let A := remainderDeterminantArms q size p.natDegree r.natDegree degree
    let B := remainderDeterminantBank q size p.natDegree r.natDegree degree
    let input := remainderPairBits p r
    (∀ (slot : Fin (2 ^ q + 1)) (bit : Fin (2 ^ q)),
      B.contents input B.depth (slot.val * S.width + bit.val) =
        modularBit ((remainderCramerWordMatrix p r degree active slot.val size).det : Word q) bit) ∧
      (∀ bit : Fin (2 * (2 ^ q * 2 ^ q)), B.contents input B.depth (A.width + bit.val)
        = input bit) := by
  intro active S A B input
  let L := 2 * (2 ^ q * 2 ^ q)
  let T := bitSource L
  let family := remainderDeterminantSchedule q size p.natDegree r.natDegree degree
  have hA := T.routeCarryAlong_contents A L AddressedGate.copy AddressedGate.copy input
  change B.contents input B.depth = _ at hA
  have hcore : (fun i : Fin A.literalCount => (AddressedGate.copy i.val).eval (T.contents input 0))
    = input :=
    funext (bitSource_contents input)
  rw [hA, hcore]
  constructor
  · intro slot bit
    have hresult : 2 ^ q ≤ S.resultCount := by
      change 2 ^ q ≤ (if Even size then bitSource (2 ^ q) else wordSubtractSchedule q).resultCount
      split <;> rfl
    let k : Fin S.width := bit.castLE (hresult.trans S.resultCount_le)
    have hw : slot.val * S.width + k.val < A.width :=
      (block_address_lt slot k).trans_le (le_max_right _ _)
    change (A.carryAlong L).contents _ A.depth (slot.val * S.width + k.val) = _
    rw [A.carryAlong_core _ _ hw]
    have hrun := broadcastFamily_contents (family := family) (blocks := 2 ^ q + 1)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) input slot k
    exact hrun.trans (remainderDeterminantSchedule_contents hsize p r degree slot.val ha hj hk bit)
  · intro bit
    exact A.carryAlong_retained _ _ le_rfl bit

/-- Address the independent determinant arms without expanding the bank. -/
theorem remainderDeterminantArmDirectory {q size pDegree rDegree degree : List Bool → ℕ}
    (hq : UnaryFn q) (hsz : DirectoryNat size) (hp : DirectoryNat pDegree) (hr : DirectoryNat
      rDegree)
    (hd : DirectoryNat degree) :
    LayerDirectory (fun x => remainderDeterminantArms (q x) (size x) (pDegree x) (rDegree x)
      (degree x)) := by
  let S := remainderDeterminantDirectory hq hsz hp hr hd (DirectoryNat.constant 0)
  refine broadcastFamilyDirectory
    (family := fun x => remainderDeterminantSchedule (q x) (size x) (pDegree x) (rDegree x)
      (degree x))
    ((DirectoryNat.twoPow hq).add (DirectoryNat.constant 1)) S ?_
  intro shape block layer wire hs hb hl hw
  exact (remainderDeterminantDirectory (hq.comp hs) (hsz.comp hs) (hp.comp hs) (hr.comp hs)
    (hd.comp hs) hb).router id_mem_FP hl hw

/-- Descriptors for the Cramer bank compute the arm index and its compact offsets. -/
theorem remainderDeterminantBankDirectory {q size pDegree rDegree degree : List Bool → ℕ}
    (hq : UnaryFn q) (hsz : DirectoryNat size) (hp : DirectoryNat pDegree) (hr : DirectoryNat
      rDegree)
    (hd : DirectoryNat degree) : LayerDirectory
      (fun x => remainderDeterminantBank (q x) (size x) (pDegree x) (rDegree x) (degree x)) := by
  let n := DirectoryNat.twoPow hq
  let L := (DirectoryNat.constant 2).mul (n.mul n)
  let A := remainderDeterminantArmDirectory hq hsz hp hr hd
  apply (LayerDirectory.source L).routeCarryAlong A L
  · intro shape layer wire hs _ hw
    exact .copy hw
  · intro shape layer wire hs _ hw
    exact .copy hw

end RelativizedClasses
