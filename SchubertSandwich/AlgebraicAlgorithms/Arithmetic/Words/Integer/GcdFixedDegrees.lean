import SchubertSandwich.AlgebraicAlgorithms.Algebra.GcdCandidateBankCorrect
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.MaskedBankGather

/-! # Read the polynomial at the selected determinant pivot -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private theorem gcdCandidateDecision_values {q size a b : ℕ}
    (input : Fin (2 * (2 ^ q * 2 ^ q)) → Bool) :
    let B := gcdCandidateBank q size a b
    let T := firstPassingSchedule q
    let S := gcdCandidateDecisionFrame q size a b
    let flags := fun i : Fin (2 ^ q) => (gcdCandidateDecisionRoute q size a b i.val).eval
      (B.contents input B.depth)
    (∀ i : Fin (2 ^ q), S.contents input S.depth i.val = T.circuit.eval flags i) ∧
      (∀ i : Fin B.resultCount, S.contents input S.depth (T.width + i.val) = B.contents input
        B.depth i.val) := by
  intro B T S flags
  have run := B.routeCarryAlong_contents T B.resultCount (gcdCandidateDecisionRoute q size a b)
    AddressedGate.copy input
  change S.contents input S.depth = _ at run
  rw [run]
  constructor
  · intro i
    rw [T.carryAlong_core _ _ (i.isLt.trans_le T.resultCount_le)]
    exact (T.eval_eq_contents flags i).symm
  · intro i
    exact T.carryAlong_retained _ _ le_rfl i

/-- Read either the normalized row numerator or the designated fallback operand. -/
def gcdCandidateRecordAddress (q size a b j bit : ℕ) : ℕ :=
  let T := firstPassingSchedule q
  let A := gcdCandidateArms q size a b
  let C := remainderCandidateSchedule q size a b 0
  T.width + if j = a then A.width + bit else j * C.width + (2 ^ q + bit)

/-- A fixed degree-pair arm returns the unscaled integer common factor. -/
abbrev integerGcdFixedDegrees (q size a b : ℕ) : LayerSchedule :=
  (gcdCandidateDecisionFrame q size a b).routeInto (maskedBankSchedule q (2 ^ q * 2 ^ q))
    (maskedBankGatherRoute q id (gcdCandidateRecordAddress q size a b))

/-- The indexed selector agrees with the exact determinant for known nonzero inputs. -/
theorem integerGcdFixedDegrees_eval {q size bits : ℕ}
    (hq : 0 < q) (hsize : size + 1 ≤ 2 ^ q)
    (hfit : remainderDeterminantBits size bits + 1 < 2 ^ q)
    {p r : ℤ[X]} (hp : p ≠ 0) (hr : r ≠ 0)
    (hs : p.natDegree + r.natDegree ≤ size)
    (hpBits : ∀ j, |p.coeff j| ≤ (2 : ℤ) ^ bits) (hrBits : ∀ j, |r.coeff j| ≤ (2 : ℤ) ^ bits)
    (k bit : Fin (2 ^ q)) :
    let P := p.map (Int.castRingHom ℚ)
    let Q := r.map (Int.castRingHom ℚ)
    let d := (EuclideanDomain.gcd P Q).natDegree
    let E := integerGcdFixedDegrees q size p.natDegree r.natDegree
    E.circuit.eval (remainderPairBits p r) ⟨k.val * 2 ^ q + bit.val, block_address_lt k bit⟩ =
      modularBit ((integerGcdCandidate p r d size).coeff k.val : Word q) bit := by
  intro P Q d E
  let n := 2 ^ q
  let a := p.natDegree
  let b := r.natDegree
  let t := firstPassingSchedule q
  let B := gcdCandidateBank q size a b
  let R := gcdCandidateArms q size a b
  let A := gcdCandidateDecisionFrame q size a b
  let C := remainderCandidateSchedule q size a b 0
  let input := remainderPairBits (q := q) p r
  have hf : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff hf).mpr hp
  have hQ : Q ≠ 0 := (Polynomial.map_ne_zero_iff hf).mpr hr
  have ha : P.natDegree = a := natDegree_map_eq_of_injective hf p
  have hb : Q.natDegree = b := natDegree_map_eq_of_injective hf r
  have hpa : d ≤ a := (natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left P Q) hP).trans_eq ha
  have hqb : d ≤ b := (natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right P Q) hQ).trans_eq hb
  have hd : d < n := lt_of_le_of_lt hpa (by
    have h := Nat.lt_of_succ_le hsize; dsimp only [a,n]; omega)
  let pivot : Fin n := ⟨d, hd⟩
  let idx : Fin (n * n) := ⟨k.val * n + bit.val, block_address_lt k bit⟩
  obtain ⟨atGood, below, _⟩ := leastSylvesterFlag_spec (q := Q) hP
  obtain ⟨hmask, hkeep⟩ := gcdCandidateDecision_values (q := q) (size := size) (a := a) (b
    := b) input
  let flags := fun j : Fin n => (gcdCandidateDecisionRoute q size a b j.val).eval (B.contents
    input B.depth)
  have hflags (j : Fin n) : flags j = leastSylvesterFlag P Q j.val :=
    gcdCandidateBank_flag hq hsize hfit p r hr (by omega) hpBits hrBits j
  have onehot (j : Fin n) : A.contents input A.depth j.val = true ↔ j = pivot := by
    rw [hmask j]
    have hbefore (i : Fin n) (hi : i.val < pivot.val) : flags i = false :=
      (hflags i).trans (below i.val hi)
    rw [firstPassingSchedule_single flags pivot ((hflags pivot).trans atGood) hbefore j]
    simp only [decide_eq_true_eq]
  have run := maskedBankGather_single (source := A) input id
    (gcdCandidateRecordAddress q size a b) pivot onehot idx
  change E.contents input E.depth idx.val = _ at run
  rw [E.eval_eq_contents input idx, run]
  by_cases he : d = a
  · rw [gcdCandidateRecordAddress, ite_eq_left he]
    let j : Fin B.resultCount := ⟨R.width + idx.val, Nat.add_lt_add_left idx.isLt R.width⟩
    change A.contents input A.depth (t.width + j.val) = _
    rw [hkeep j, gcdCandidateBank_first input idx, integerGcdCandidate, ite_eq_left he]
    have hr := remainderFrameCoeff_read p r false k bit
    simp only [Bool.toNat_false, zero_mul, zero_add, Bool.false_eq_true, ite_false] at hr
    exact (bitSource_contents input _).symm.trans hr
  · rw [gcdCandidateRecordAddress, ite_eq_right he]
    have hC : n + n*n ≤ C.width := le_max_right _ _
    let i : Fin C.width := ⟨n + idx.val, (Nat.add_lt_add_left idx.isLt n).trans_le hC⟩
    let j : Fin B.resultCount := ⟨pivot.val * C.width + i.val,
      (block_address_lt pivot i).trans_le ((le_max_right _ _).trans (Nat.le_add_right _ _))⟩
    change A.contents input A.depth (t.width + j.val) = _
    rw [hkeep j, gcdCandidateBank_arm input pivot i, integerGcdCandidate, ite_eq_right he]
    have hdet : signedWordFits n (integerRemainderFrame p r d size).det :=
      intDeterminant_fits hfit _ (integerRemainderFrame_entry_bound d size bits hpBits hrBits)
    have hr := (remainderCandidateSchedule_run hsize hq p r d (by omega) hpa hqb hdet).2 k bit
    rw [hr]
    by_cases hz : k.val = n - 1
    · have hlt : d < k.val := by have := lt_of_le_of_ne hpa he; dsimp only [n] at hz; omega
      have hzero : (integerGcdCandidate p r d size).coeff k.val = 0 :=
        coeff_eq_zero_of_natDegree_lt ((integerGcdCandidate_natDegree hp hs).trans_lt hlt)
      rw [integerGcdCandidate, ite_eq_right he] at hzero
      rw [ite_eq_left hz, hzero]
      simp [modularBit]
    · rw [ite_eq_right hz]

/-- The fixed-degree selector's gate descriptors only use the two packed offsets. -/
theorem integerGcdFixedDegreesDirectory {q size a b : List Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat size) (ha : DirectoryNat a) (hb : DirectoryNat b) :
    LayerDirectory (fun x => integerGcdFixedDegrees (q x) (size x) (a x) (b x)) := by
  let w := DirectoryNat.twoPow hq
  let D := gcdCandidateDecisionDirectory hq hs ha hb
  let C := remainderCandidateDirectory hq hs ha hb (DirectoryNat.constant 0)
  let T := firstPassingDirectory hq
  apply maskedBankGatherDirectory D hq (w.mul w)
  · intro shape slot hf ho
    exact ho
  · intro shape slot bit hf ho hi
    let n := w.comp hf
    let size' := n.mul (C.width.comp hf)
    let hwidth := DirectoryNat.max (C.literalCount.comp hf) size'
    exact (T.width.comp hf).add (DirectoryNat.branch (ho.eq (ha.comp hf))
      (hwidth.add hi) ((ho.mul (C.width.comp hf)).add (n.add hi)))

end RelativizedClasses
