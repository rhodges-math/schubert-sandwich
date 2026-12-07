import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.GcdCandidateBank
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.CramerCapacity
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.GcdRepresentative
import SchubertSandwich.AlgebraicAlgorithms.Algebra.FirstPassingExactMask

/-! # Exact first-pivot masks in the simultaneous integer Cramer bank -/

namespace RelativizedClasses

open Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private theorem remainderCandidate_sharedWidth (q size a b j : ℕ) :
    (remainderCandidateSchedule q size a b j).width =
      (remainderCandidateSchedule q size a b 0).width := rfl

private theorem remainderCandidate_sharedDepth (q size a b j : ℕ) :
    (remainderCandidateSchedule q size a b j).depth =
      (remainderCandidateSchedule q size a b 0).depth := rfl

private theorem remainderCandidate_sharedLiterals (q size a b j : ℕ) :
    (remainderCandidateSchedule q size a b j).literalCount = 2 * (2 ^ q * 2 ^ q) := rfl

/-- A candidate arm sees the original coefficient array. -/
theorem gcdCandidateBank_arm {q size a b : ℕ}
    (input : Fin (2 * (2 ^ q * 2 ^ q)) → Bool) (arm : Fin (2 ^ q))
    (i : Fin (remainderCandidateSchedule q size a b 0).width) :
    let B := gcdCandidateBank q size a b
    let W := (remainderCandidateSchedule q size a b 0).width
    let S := remainderCandidateSchedule q size a b arm.val
    B.contents input B.depth (arm.val * W + i.val) = S.contents input S.depth i.val := by
  intro B W S
  let family := remainderCandidateSchedule q size a b
  let n := 2 ^ q
  let R := gcdCandidateArms q size a b
  let T := bitSource (2 * (n * n))
  have e := T.routeCarryAlong_contents R (n * n) AddressedGate.copy AddressedGate.copy input
  change B.contents input B.depth = _ at e
  have ep : (fun i : Fin R.literalCount => (AddressedGate.copy i.val).eval (T.contents input 0)) =
      input := funext (bitSource_contents input)
  have hl (j : Fin n) : (family j.val).literalCount = (family 0).literalCount :=
    (remainderCandidate_sharedLiterals q size a b j.val).trans
      (remainderCandidate_sharedLiterals q size a b 0).symm
  have hw (j : Fin n) : (family j.val).width = (family 0).width :=
    remainderCandidate_sharedWidth q size a b j.val
  have hd (j : Fin n) : (family j.val).depth = (family 0).depth :=
    remainderCandidate_sharedDepth q size a b j.val
  have hn : arm.val * W + i.val < R.width :=
    (block_address_lt arm i).trans_le (le_max_right _ _)
  rw [e, ep, R.carryAlong_core _ _ hn]
  have hi : input ∘ Fin.cast (hl arm) = input := by funext k; rfl
  have run := broadcastFamily_contents (family := family) (blocks := n) hl hw hd input arm i
  rw [hi] at run
  exact run.trans (congrArg (fun depth => S.contents input depth i.val) (hd arm).symm)

/-- The first operand's packed coefficients remain available alongside the candidate bank. -/
theorem gcdCandidateBank_first {q size a b : ℕ}
    (input : Fin (2 * (2 ^ q * 2 ^ q)) → Bool) (i : Fin (2 ^ q * 2 ^ q)) :
    let B := gcdCandidateBank q size a b
    let R := gcdCandidateArms q size a b
    B.contents input B.depth (R.width + i.val) =
      input (i.castLE (by rw [two_mul]; exact Nat.le_add_left _ _)) := by
  intro B R
  let T := bitSource (2 * (2 ^ q * 2 ^ q))
  have run := T.routeCarryAlong_contents R (2 ^ q * 2 ^ q)
    AddressedGate.copy AddressedGate.copy input
  change B.contents input B.depth = _ at run
  rw [run, R.carryAlong_retained _ _ le_rfl i]
  let j : Fin (2 * (2 ^ q * 2 ^ q)) := i.castLE (by rw [two_mul]; exact Nat.le_add_left _ _)
  change (bitSource (2 * (2 ^ q * 2 ^ q))).contents input 0 j.val = input j
  exact bitSource_contents input j

/-- The candidate flag is the exact rational Sylvester test under a common signed width envelope. -/
theorem gcdCandidateBank_flag {q size bits : ℕ}
    (hq : 0 < q) (hsize : size + 1 ≤ 2 ^ q)
    (hfit : remainderDeterminantBits size bits + 1 < 2 ^ q)
    (p r : ℤ[X]) (hr : r ≠ 0) (ha : r.natDegree + p.natDegree ≤ size)
    (hpBits : ∀ j, |p.coeff j| ≤ (2 : ℤ) ^ bits) (hrBits : ∀ j, |r.coeff j| ≤ (2 : ℤ) ^ bits)
    (j : Fin (2 ^ q)) :
    let B := gcdCandidateBank q size p.natDegree r.natDegree
    let P := p.map (Int.castRingHom ℚ)
    let Q := r.map (Int.castRingHom ℚ)
    (gcdCandidateDecisionRoute q size p.natDegree r.natDegree j.val).eval
      (B.contents (remainderPairBits p r) B.depth) = leastSylvesterFlag P Q j.val := by
  intro B P Q
  have hf : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hpdeg : P.natDegree = p.natDegree := natDegree_map_eq_of_injective hf p
  have hrdeg : Q.natDegree = r.natDegree := natDegree_map_eq_of_injective hf r
  have hQ : Q ≠ 0 := (Polynomial.map_ne_zero_iff hf).mpr hr
  simp only [gcdCandidateDecisionRoute, leastSylvesterFlag, hpdeg, hrdeg]
  by_cases h : j.val = p.natDegree
  · rw [ite_eq_left h, ite_eq_left h, AddressedGate.eval]
  rw [ite_eq_right h, ite_eq_right h]
  by_cases hpq : j.val < p.natDegree ∧ j.val ≤ r.natDegree
  · rw [ite_eq_left hpq, ite_eq_left ⟨hQ, hpq⟩, AddressedGate.eval]
    let C := remainderCandidateSchedule q size p.natDegree r.natDegree 0
    have hC : 2 ^ q ≤ C.resultCount := Nat.le_add_right _ _
    let i : Fin C.width := ⟨0, (Nat.two_pow_pos q).trans_le (hC.trans C.resultCount_le)⟩
    have hi : j.val * (remainderCandidateSchedule q size p.natDegree r.natDegree 0).width =
        j.val * (remainderCandidateSchedule q size p.natDegree r.natDegree 0).width + i.val :=
      (Nat.add_zero _).symm
    rw [hi, gcdCandidateBank_arm (remainderPairBits p r) j i]
    have hb : signedWordFits (2 ^ q) (integerRemainderFrame p r j.val size).det := by
      exact intDeterminant_fits hfit _ (integerRemainderFrame_entry_bound j.val size bits
        hpBits hrBits)
    rw [(remainderCandidateSchedule_run hsize hq p r j.val ha hpq.1.le hpq.2 hb).1]
    have hs : remainderCoefficientCount P Q j.val ≤ size := by
      unfold remainderCoefficientCount
      rw [hpdeg, hrdeg]
      omega
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact integerRemainderFrame_det_ne_zero_iff p r j.val size hs
  · rw [ite_eq_right hpq, ite_eq_right (fun h => hpq h.2), AddressedGate.eval]

end RelativizedClasses
