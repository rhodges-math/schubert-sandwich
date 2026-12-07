import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.NumeratorSchedule
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.WordZero

/-! # One candidate determinant test and its numerator coefficient array -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The determinant word occupies the last row of the Cramer tensor. -/
def remainderCandidateFlagRoute (q wire : ℕ) : AddressedGate :=
  .copy ((2 ^ q - 1) * (wordSumSchedule q).width + wire)

/-- The other rows hold the coefficient prefix in word order. -/
def remainderCandidateCoeffRoute (q wire : ℕ) : AddressedGate :=
  if wire / (2 ^ q) = 2 ^ q - 1 then .constant false
  else .copy (wire / (2 ^ q) * (wordSumSchedule q).width + wire % (2 ^ q))

/-- Keep the coefficient bits while computing the determinant's nonzero flag. -/
abbrev remainderCandidateSchedule (q size pDegree rDegree degree : ℕ) : LayerSchedule :=
  let n := 2 ^ q
  let S := remainderNumeratorSchedule q size pDegree rDegree degree
  let A := balancedDisjunction q
  S.routeInto (A.carryAlong (n * n))
    (A.carryRoute (remainderCandidateFlagRoute q) (remainderCandidateCoeffRoute q))

/-- A fitting determinant's flag is exact, and every ordinary coefficient bit is unmodified. -/
theorem remainderCandidateSchedule_run {q size : ℕ}
    (hsize : size + 1 ≤ 2 ^ q) (hq : 0 < q) (p r : ℤ[X]) (degree : ℕ)
    (ha : r.natDegree + p.natDegree ≤ size) (hj : degree ≤ p.natDegree) (hk : degree ≤ r.natDegree)
    (hfit : signedWordFits (2 ^ q) (integerRemainderFrame p r degree size).det) :
    let S := remainderCandidateSchedule q size p.natDegree r.natDegree degree
    let input := remainderPairBits p r
    (S.contents input S.depth 0 = decide ((integerRemainderFrame p r degree size).det ≠ 0)) ∧
      ∀ (k b : Fin (2 ^ q)),
        S.contents input S.depth (2 ^ q + (k.val * 2 ^ q + b.val)) =
          if k.val = 2 ^ q - 1 then false
          else modularBit (↑((integerRemainderNumerator p r degree size).coeff k.val) : Word
            q) b := by
  intro S input
  let n := 2 ^ q
  let A := balancedDisjunction q
  let T := remainderNumeratorSchedule q size p.natDegree r.natDegree degree
  let D := (integerRemainderFrame p r degree size).det
  let F := fun i : Fin (n * n) =>
    (remainderCandidateCoeffRoute q i.val).eval (T.contents input T.depth)
  have run := T.routeCarryAlong_contents A (n * n) (remainderCandidateFlagRoute q)
    (remainderCandidateCoeffRoute q) input
  change S.contents input S.depth = _ at run
  have hflags : (fun i : Fin A.literalCount => (remainderCandidateFlagRoute q i.val).eval
      (T.contents input T.depth)) = modularBit (D : Word q) := by
    funext i
    exact remainderNumeratorSchedule_denominator hsize hq p r degree ha hj hk i
  rw [run, hflags]
  constructor
  · rw [A.carryAlong_core _ _ (Nat.two_pow_pos q)]
    change A.contents (modularBit (D : Word q)) A.depth ((0 : Fin 1).val) = _
    rw [← A.eval_eq_contents, balancedDisjunction_eval]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact exists_modularBit_intCast_iff (Nat.two_pow_pos q) hfit
  · intro k b
    let slot : Fin (n * n) := ⟨k.val * n + b.val, block_address_lt k b⟩
    change (A.carryAlong (n * n)).contents (A.carryInputs (modularBit (D : Word q)) F) A.depth
      (A.width + slot.val) = _
    rw [A.carryAlong_retained _ _ le_rfl slot]
    unfold F remainderCandidateCoeffRoute
    have hd : slot.val / 2 ^ q = k.val := block_address_div k b
    have hm : slot.val % 2 ^ q = b.val := block_address_mod k b
    rw [hd, hm]
    by_cases hrow : k.val = 2 ^ q - 1
    · rw [ite_eq_left hrow, ite_eq_left hrow, AddressedGate.eval]
    · rw [ite_eq_right hrow, ite_eq_right hrow, AddressedGate.eval]
      exact remainderNumeratorSchedule_coeff hsize hq p r degree ha hj hk k b hrow

/-- Reading a candidate's output requires only fixed-radix addresses. -/
theorem remainderCandidateDirectory {q size pDegree rDegree degree : List Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat size) (hp : DirectoryNat pDegree) (hr : DirectoryNat
      rDegree)
    (hd : DirectoryNat degree) :
    LayerDirectory (fun x => remainderCandidateSchedule (q x) (size x) (pDegree x) (rDegree x)
      (degree x)) := by
  let n := DirectoryNat.twoPow hq
  let c := DirectoryNat.constant
  apply (remainderNumeratorDirectory hq hs hp hr hd).routeCarryAlong
    (balancedDisjunctionDirectory hq) (n.mul n)
  · intro shape layer wire hs _ hw
    let w := n.comp hs
    let W := (wordSumDirectory hq).width.comp hs
    exact .copy (((w.sub (c 1)).mul W).add hw)
  · intro shape layer wire hs _ hw
    let w := n.comp hs
    let W := (wordSumDirectory hq).width.comp hs
    exact .branch ((hw.div w).eq (w.sub (c 1))) (DirectoryGate.constant false)
      (.copy (((hw.div w).mul W).add (hw.mod w)))

end RelativizedClasses
