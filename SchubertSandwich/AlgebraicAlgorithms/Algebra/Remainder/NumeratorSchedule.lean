import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.RemainderCramer
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.DeterminantBank
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.FactorBankRouting
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.PowerLayout

/-! # Parallel dot products for exact integer Cramer numerator coefficients -/

namespace RelativizedClasses

open Polynomial PolynomialSystems Finset Complexity
open scoped Polynomial BigOperators

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The last tensor row returns the shared denominator. Every other row returns an integer
coefficient. -/
def remainderNumeratorOperand (q size pDegree rDegree degree row term factor bit : ℕ)
    : AddressedGate :=
  let n := 2 ^ q
  let S := remainderDeterminantSchedule q size pDegree rDegree degree 0
  let A := remainderDeterminantArms q size pDegree rDegree degree
  let rCount := rDegree - degree
  let active := rCount + (pDegree - degree)
  let j := if term < rCount then term else term - rCount
  if row = n - 1 then
    if factor = 0 then
      if term = 0 then .copy (n * S.width + bit) else .constant false
    else .constant (decide (bit = 0))
  else if factor = 0 then
    if term < active then .copy (term * S.width + bit) else .constant false
  else if factor = 1 then
    if j ≤ row then .copy (A.width + ((if term < rCount then 0 else n * n) + ((row - j) * n + bit)))
    else .constant false
  else .constant (decide (bit = 0))

/-- Balanced products and sums reconstruct one word per coefficient. -/
abbrev remainderNumeratorSchedule (q size pDegree rDegree degree : ℕ) : LayerSchedule :=
  wordProductSums (remainderDeterminantBank q size pDegree rDegree degree) q
    (wordProductFactorRoute q (remainderNumeratorOperand q size pDegree rDegree degree))

private def remainderShiftedCoefficient (p r : ℤ[X]) (degree row term : ℕ) : ℤ :=
  if term < r.natDegree - degree then
    if term ≤ row then p.coeff (row - term) else 0
  else if term - (r.natDegree - degree) ≤ row then
    r.coeff (row - (term - (r.natDegree - degree))) else 0

private def remainderNumeratorValue {q : ℕ} (p r : ℤ[X]) (size degree row term factor : ℕ)
    : Word q :=
  let a := (r.natDegree - degree) + (p.natDegree - degree)
  if row = 2 ^ q - 1 then
    if factor = 0 then
      if term = 0 then (remainderCramerWordMatrix p r degree a (2 ^ q) size).det else 0
    else 1
  else if factor = 0 then
    if term < a then (remainderCramerWordMatrix p r degree a term size).det else 0
  else if factor = 1 then remainderShiftedCoefficient p r degree row term
  else 1

private theorem remainderNumeratorOperand_eval {q size : ℕ} (hsize : size + 1 ≤ 2 ^ q)
    (p r : ℤ[X]) (degree : ℕ) (ha : r.natDegree + p.natDegree ≤ size)
    (hj : degree ≤ p.natDegree) (hk : degree ≤ r.natDegree)
    (row term factor bit : Fin (2 ^ q)) :
    let B := remainderDeterminantBank q size p.natDegree r.natDegree degree
    (remainderNumeratorOperand q size p.natDegree r.natDegree degree row.val term.val factor.val
      bit.val).eval
      (B.contents (remainderPairBits p r) B.depth) =
      modularBit (remainderNumeratorValue (q := q) p r size degree row.val term.val factor.val)
        bit := by
  intro B
  let S := remainderDeterminantSchedule q size p.natDegree r.natDegree degree 0
  let A := remainderDeterminantArms q size p.natDegree r.natDegree degree
  let n := 2 ^ q
  let a := (r.natDegree - degree) + (p.natDegree - degree)
  obtain ⟨hdet, hhold⟩ := remainderDeterminantBank_contents hsize p r degree ha hj hk
  have hold (second : Bool) (k : Fin n) :
      B.contents (remainderPairBits p r) B.depth (A.width + (second.toNat * (n * n) + (k.val *
        n + bit.val))) =
        modularBit ((if second then r else p).coeff k.val : Word q) bit := by
    let i : Fin (2 * (n * n)) := ⟨second.toNat * (n * n) + (k.val * n + bit.val), by
      let bk : Fin n := bit
      have ht : k.val * n + bk.val < n * n := block_address_lt k bk
      cases second
      · simpa only [Bool.toNat_false, zero_mul, zero_add] using ht.trans_le (by omega : n * n
          ≤ 2 * (n * n))
      · simpa only [Bool.toNat_true, one_mul, two_mul] using Nat.add_lt_add_left ht (n * n)⟩
    exact (hhold i).trans ((bitSource_contents (remainderPairBits p r) i).symm.trans
      (remainderFrameCoeff_read p r second k bit))
  simp only [remainderNumeratorOperand, remainderNumeratorValue]
  by_cases hd : row.val = 2 ^ q - 1
  · rw [ite_eq_left hd, ite_eq_left hd]
    by_cases h0 : factor.val = 0
    · rw [ite_eq_left h0, ite_eq_left h0]
      by_cases hterm : term.val = 0
      · rw [ite_eq_left hterm, ite_eq_left hterm, AddressedGate.eval]
        exact hdet (Fin.last _) bit
      · simp [hterm, AddressedGate.eval, modularBit]
    · rw [ite_eq_right h0, ite_eq_right h0, AddressedGate.eval, modularBit_one]
  · rw [ite_eq_right hd, ite_eq_right hd]
    by_cases h0 : factor.val = 0
    · rw [ite_eq_left h0, ite_eq_left h0]
      by_cases ht : term.val < (r.natDegree - degree) + (p.natDegree - degree)
      · rw [ite_eq_left ht, ite_eq_left ht, AddressedGate.eval]
        exact hdet term.castSucc bit
      · simp [ht, AddressedGate.eval, modularBit]
    · rw [ite_eq_right h0, ite_eq_right h0]
      by_cases h1 : factor.val = 1
      · rw [ite_eq_left h1, ite_eq_left h1, remainderShiftedCoefficient]
        by_cases ht : term.val < r.natDegree - degree
        · rw [ite_eq_left ht, ite_eq_left ht, ite_eq_left ht]
          by_cases h : term.val ≤ row.val
          · rw [ite_eq_left h, ite_eq_left h, AddressedGate.eval, zero_add]
            have e : row.val - term.val < n := (Nat.sub_le _ _).trans_lt row.isLt
            simpa only [Bool.toNat_false, zero_mul, zero_add, Bool.false_eq_true, ite_false] using
              hold false ⟨row.val - term.val, e⟩
          · simp [h, AddressedGate.eval, modularBit]
        · rw [ite_eq_right ht, ite_eq_right ht, ite_eq_right ht]
          let k := term.val - (r.natDegree - degree)
          by_cases h : k ≤ row.val
          · rw [ite_eq_left h, ite_eq_left h, AddressedGate.eval]
            have e : row.val - k < n := (Nat.sub_le _ _).trans_lt row.isLt
            simpa only [Bool.toNat_true, one_mul, ite_true] using hold true ⟨row.val - k, e⟩
          · simp [k, h, AddressedGate.eval, modularBit]
      · rw [ite_eq_right h1, ite_eq_right h1, AddressedGate.eval, modularBit_one]

/-- The tensor value is the specified sum of products of addressed determinant words. -/
theorem remainderNumeratorSchedule_words {q size : ℕ} (hsize : size + 1 ≤ 2 ^ q)
    (p r : ℤ[X]) (degree : ℕ) (ha : r.natDegree + p.natDegree ≤ size)
    (hj : degree ≤ p.natDegree) (hk : degree ≤ r.natDegree) (row bit : Fin (2 ^ q)) :
    let S := remainderNumeratorSchedule q size p.natDegree r.natDegree degree
    S.contents (remainderPairBits p r) S.depth (row.val * (wordSumSchedule q).width + bit.val) =
      modularBit (∑ term : Fin (2 ^ q), ∏ f ∈ Finset.range (2 ^ q),
        remainderNumeratorValue (q := q) p r size degree row.val term.val f) bit :=
  wordProductSums_routedContents
    (source := remainderDeterminantBank q size p.natDegree r.natDegree degree)
    (factor := remainderNumeratorOperand q size p.natDegree r.natDegree degree)
    (remainderPairBits p r) (remainderNumeratorValue p r size degree)
    (remainderNumeratorOperand_eval hsize p r degree ha hj hk) row bit

private theorem prod_two_factors {M : Type*} [CommMonoid M] {count : ℕ} (h : 2 ≤ count)
    (a b : M) :
    (∏ j ∈ Finset.range count, if j = 0 then a else if j = 1 then b else 1) = a * b := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
  rw [hr, Finset.prod_range_add]
  have htail : (∏ j ∈ Finset.range r,
      if 2 + j = 0 then a else if 2 + j = 1 then b else 1) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [htail, mul_one, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
  simp

/-- An ordinary row returns exactly the corresponding reduced integer numerator coefficient. -/
theorem remainderNumeratorSchedule_coeff {q size : ℕ} (hsize : size + 1 ≤ 2 ^ q)
    (hq : 0 < q) (p r : ℤ[X]) (degree : ℕ) (ha : r.natDegree + p.natDegree ≤ size)
    (hj : degree ≤ p.natDegree) (hk : degree ≤ r.natDegree) (row bit : Fin (2 ^ q))
    (hrow : row.val ≠ 2 ^ q - 1) :
    let S := remainderNumeratorSchedule q size p.natDegree r.natDegree degree
    S.contents (remainderPairBits p r) S.depth (row.val * (wordSumSchedule q).width + bit.val) =
      modularBit (↑((integerRemainderNumerator p r degree size).coeff row.val) : Word q) bit := by
  intro S
  let active := (r.natDegree - degree) + (p.natDegree - degree)
  let M := fun term : ℕ => (remainderCramerWordMatrix p r degree active term size).det
  let x := fun term => if term < active then (M term : Word q) else 0
  let y := fun term => (remainderShiftedCoefficient p r degree row.val term : Word q)
  have hactive : active ≤ 2 ^ q := by
    have hh := Nat.le_succ size |>.trans hsize
    dsimp only [active]
    omega
  have htwo : 2 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide : 0 < 2) hq
  have hprod (term : Fin (2 ^ q)) :
      (∏ f ∈ Finset.range (2 ^ q),
        remainderNumeratorValue (q := q) p r size degree row.val term.val f) = x term * y term := by
    simpa only [remainderNumeratorValue, ite_eq_right hrow, x, y, M, active] using
      prod_two_factors htwo (x term) (y term)
  have hcast : (↑((integerRemainderNumerator p r degree size).coeff row.val) : Word q) =
      ∑ t ∈ Finset.range active, (M t : Word q) * y t := by
    rw [integerRemainderNumerator_coeff]
    let A := remainderCoefficientCount (p.map (Int.castRingHom ℚ)) (r.map (Int.castRingHom
      ℚ)) degree
    have hf : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
    have he : A = active := by
      simp only [A, active, remainderCoefficientCount, natDegree_map_eq_of_injective hf]
    change (↑(∑ j : Fin A, (remainderCramerWordMatrix p r degree A j.val size).det *
      remainderShiftedCoefficient p r degree row.val j.val) : Word q) = _
    rw [he, Fin.sum_univ_eq_sum_range (fun j : ℕ => M j * remainderShiftedCoefficient p r
      degree row.val j)]
    simp only [Int.cast_sum, Int.cast_mul, y]
  rw [remainderNumeratorSchedule_words hsize p r degree ha hj hk, hcast]
  congr 1
  simp_rw [hprod]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => x j * y j)]
  calc
    _ = ∑ term ∈ Finset.range active, x term * y term := by
      symm
      apply Finset.sum_subset (Finset.range_mono hactive)
      intro term hterm hn
      have hz : ¬ term < active := fun h => hn (Finset.mem_range.mpr h)
      simp [x, hz]
    _ = _ := Finset.sum_congr rfl fun i hi => by simp [x, Finset.mem_range.mp hi]

/-- The last output row is the retained common-scale determinant. -/
theorem remainderNumeratorSchedule_denominator {q size : ℕ} (hsize : size + 1 ≤ 2 ^ q)
    (hq : 0 < q) (p r : ℤ[X]) (degree : ℕ) (ha : r.natDegree + p.natDegree ≤ size)
    (hj : degree ≤ p.natDegree) (hk : degree ≤ r.natDegree) (bit : Fin (2 ^ q)) :
    let S := remainderNumeratorSchedule q size p.natDegree r.natDegree degree
    S.contents (remainderPairBits p r) S.depth ((2 ^ q - 1) * (wordSumSchedule q).width + bit.val) =
      modularBit ((integerRemainderFrame p r degree size).det : Word q) bit := by
  intro S
  let row : Fin (2 ^ q) := ⟨2 ^ q - 1, by have h := Nat.two_pow_pos q; omega⟩
  let active := (r.natDegree - degree) + (p.natDegree - degree)
  let D := (integerRemainderFrame p r degree size).det
  have hactive : active ≤ 2 ^ q := by
    have hh := Nat.le_succ size |>.trans hsize
    dsimp only [active]
    omega
  have hM : remainderCramerWordMatrix p r degree active (2 ^ q) size =
      integerRemainderFrame p r degree size := by
    ext i j
    simp [remainderCramerWordMatrix, not_lt.mpr hactive]
  have htwo : 2 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide : 0 < 2) hq
  have hread := remainderNumeratorSchedule_words hsize p r degree ha hj hk row bit
  change S.contents (remainderPairBits p r) S.depth (row.val * (wordSumSchedule q).width +
    bit.val) = _
  rw [hread]
  congr 1
  have hprod (term : Fin (2 ^ q)) :
      (∏ f ∈ Finset.range (2 ^ q),
        remainderNumeratorValue (q := q) p r size degree row.val term.val f) =
        if term.val = 0 then (D : Word q) else 0 := by
    have h := prod_two_factors htwo (if term.val = 0 then (D : Word q) else 0) 1
    simp only [mul_one] at h
    rw [← h]
    apply Finset.prod_congr rfl
    intro f _
    simp only [remainderNumeratorValue, row, ite_true, active, hM, D]
    by_cases hf : f = 0 <;> simp [hf]
  simp_rw [hprod]
  rw [Finset.sum_eq_single (0 : Fin (2 ^ q))]
  · rfl
  · intro i _ hi
    exact ite_eq_right (fun h => hi (Fin.ext h))
  · simp

/-- The common factor's dot-product directory uses only compact index calculations. -/
theorem remainderNumeratorDirectory {q size pDegree rDegree degree : List Bool → ℕ}
    (hq : UnaryFn q) (hsz : DirectoryNat size) (hp : DirectoryNat pDegree)
    (hr : DirectoryNat rDegree) (hd : DirectoryNat degree) :
    LayerDirectory (fun x => remainderNumeratorSchedule (q x) (size x) (pDegree x) (rDegree x)
      (degree x)) := by
  apply wordProductSumsDirectory (remainderDeterminantBankDirectory hq hsz hp hr hd) hq
  apply wordProductFactorDirectory hq
  intro shape row term factor bit hs hw ht hf hb
  let c := DirectoryNat.constant
  let n := (DirectoryNat.twoPow hq).comp hs
  let S := (remainderDeterminantDirectory hq hsz hp hr hd (c 0)).width.comp hs
  let A := (remainderDeterminantArmDirectory hq hsz hp hr hd).width.comp hs
  let r := (hr.comp hs).sub (hd.comp hs)
  let a := r.add ((hp.comp hs).sub (hd.comp hs))
  let left := ht.lt r
  let j := DirectoryNat.branch left ht (ht.sub r)
  let off := DirectoryNat.branch left (c 0) (n.mul n)
  let constant := DirectoryGate.test (hb.eq (c 0))
  let f := DirectoryGate.constant false
  exact .branch (hw.eq (n.sub (c 1)))
    (.branch (hf.eq (c 0)) (.branch (ht.eq (c 0)) (.copy ((n.mul S).add hb)) f) constant)
    (.branch (hf.eq (c 0))
      (.branch (ht.lt a) (.copy ((ht.mul S).add hb)) f)
      (.branch (hf.eq (c 1)) (.branch (j.le hw) (.copy (A.add (off.add (((hw.sub j).mul
        n).add hb)))) f)
        constant))

end RelativizedClasses
