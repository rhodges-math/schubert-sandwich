import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Squarefree.Dispatch
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Integer.DerivLeafSchedule
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.SquarefreeLayers
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.MagnitudeDirectory
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Squarefree.Widths

/-! # Prepare the gcd with one derivative before degree-dispatched division -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private theorem integerGcdPair_derivative_constant {p : ℤ[X]} (hp : p ≠ 0)
    {size : ℕ} (hs : p.natDegree + p.derivative.natDegree ≤ size) (hz : p.natDegree = 0) :
    integerGcdPair p p.derivative size = p := by
  have hd := integerGcdPair_degree_le p p.derivative hs
  have hr : p.derivative.natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((natDegree_derivative_le p).trans (by omega))
  have he : (integerGcdPair p p.derivative size).natDegree = p.natDegree := by
    omega
  rw [integerGcdPair, ite_eq_right hp, integerGcdCandidate_natDegree hp hs] at he
  rw [integerGcdPair, ite_eq_right hp, integerGcdCandidate, ite_eq_left he]

/-- The exact common-factor frame has a bounded degree and coefficient height. -/
theorem integerSquarefreeGcd_bounds {p : ℤ[X]} (hp : p ≠ 0) {size degree bits : ℕ}
    (hdeg : degree + degree ≤ size) (hd : p.natDegree ≤ degree)
    (hc : ∀ i, |p.coeff i| ≤ (2 : ℤ) ^ bits) :
    let r := integerGcdPair p p.derivative size
    r ≠ 0 ∧ r.natDegree ≤ p.natDegree ∧
      (∀ i, |r.coeff i| ≤ (2 : ℤ) ^ integerSquarefreeGcdBits size degree bits) := by
  intro r
  have hd' : p.derivative.natDegree ≤ p.natDegree :=
    (natDegree_derivative_le p).trans (Nat.sub_le _ _)
  have hs : p.natDegree + p.derivative.natDegree ≤ size := by omega
  have hr : r.natDegree ≤ p.natDegree := (integerGcdPair_degree_le p _ hs).trans (max_le le_rfl hd')
  have hN : r ≠ 0 := by
    rw [show r = integerGcdPair p p.derivative size from rfl, integerGcdPair, ite_eq_right hp]
    exact (integerGcdCandidate_spec hp hs).1
  have hleft (i : ℕ) : |p.coeff i| ≤ (2 : ℤ) ^ (bits + degree * degree) :=
    (hc i).trans (pow_le_pow_right₀ (by decide) (Nat.le_add_right _ _))
  refine ⟨hN, hr, fun i => ?_⟩
  by_cases hz : p.natDegree = 0
  · rw [show r = p from integerGcdPair_derivative_constant hp hs hz]
    exact (hleft i).trans (pow_le_pow_right₀ (by decide) (by
      unfold integerSquarefreeGcdBits remainderNumeratorBits
      omega))
  · have hpos : 1 ≤ degree := by omega
    have hright (i : ℕ) : |p.derivative.coeff i| ≤ (2 : ℤ) ^ (bits + degree * degree) := by
      simpa only [Function.iterate_one] using integer_iteratedDerivative_coeff_bound hd hc 1 i hpos
    change |(integerGcdPair p p.derivative size).coeff i| ≤ _
    rw [integerGcdPair, ite_eq_right hp, integerGcdCandidate]
    split
    · exact (hleft i).trans (pow_le_pow_right₀ (by decide) (by
        unfold integerSquarefreeGcdBits remainderNumeratorBits
        omega))
    · exact integerRemainderNumerator_bound _ _ _ i hs hleft hright

/-- Place the gcd arm, the degree flags, and the untouched input on one frame. -/
abbrev squarefreeDivisorFrame (q size : ℕ) : LayerSchedule :=
  (derivativeLeafSchedule q size 1).parallelPair
    ((parallelDegreeMask q).parallelPair (bitSource (2 ^ q * 2 ^ q)))

/-- A constant polynomial is itself the desired gcd; otherwise use the derivative arm. -/
def squarefreeDivisorRoute (q w : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let a := n * n
  if w = 0 then .copy a
  else if w - 1 < a then .copy (a + n + (w - 1))
  else .copy (w - 1 - a)

/-- Select the gcd with the derivative, including the constant case. -/
abbrev squarefreeDivisorSchedule (q size : ℕ) : LayerSchedule :=
  (squarefreeDivisorFrame q size).routeInto (wordMuxSchedule (2 ^ q * 2 ^ q))
    (squarefreeDivisorRoute q)

private theorem squarefreeDivisorSchedule_load {q size : ℕ} (input : Fin (2 ^ q * 2 ^ q) → Bool) :
    let F := squarefreeDivisorFrame q size
    let D := derivativeLeafSchedule q size 1
    let M := parallelDegreeMask q
    (fun w : Fin (wordMuxSchedule (2 ^ q * 2 ^ q)).literalCount =>
      (squarefreeDivisorRoute q w.val).eval (F.contents input F.depth)) =
    wordMuxInputs (M.circuit.eval input 0) input (D.circuit.eval input) := by
  intro F D M
  let n := 2 ^ q
  let a := n * n
  let B := bitSource a
  let P := M.parallelPair B
  funext w
  change (if w.val = 0 then .copy a else if w.val - 1 < a then .copy (a + n + (w.val - 1))
    else AddressedGate.copy (w.val - 1 - a)).eval _ = _
  by_cases hz : w.val = 0
  · rw [ite_eq_left hz, AddressedGate.eval, wordMuxInputs, dite_eq_left hz]
    let i : Fin M.resultCount := 0
    let j : Fin P.resultCount := i.castLE (Nat.le_add_right _ _)
    let k : Fin F.resultCount := ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩
    change F.contents input F.depth k.val = _
    rw [← F.eval_eq_contents input k, D.parallelPair_right (b := P) rfl input j]
    change P.circuit.eval input j = M.circuit.eval input 0
    exact M.parallelPair_left (b := B) rfl input i
  · rw [ite_eq_right hz, wordMuxInputs, dite_eq_right hz]
    by_cases h : w.val - 1 < a
    · rw [ite_eq_left h, dite_eq_left h, AddressedGate.eval]
      let i : Fin B.resultCount := ⟨w.val - 1, h⟩
      let j : Fin P.resultCount := ⟨M.resultCount + i.val, Nat.add_lt_add_left i.isLt M.resultCount⟩
      let k : Fin F.resultCount := ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩
      rw [Nat.add_assoc a n]
      change F.contents input F.depth k.val = _
      rw [← F.eval_eq_contents input k, D.parallelPair_right (b := P) rfl input j]
      change (M.parallelPair B).circuit.eval input
        ⟨M.resultCount + i.val, Nat.add_lt_add_left i.isLt M.resultCount⟩ = _
      rw [M.parallelPair_right (b := B) rfl input i, B.eval_eq_contents, bitSource_contents]
      rfl
    · rw [ite_eq_right h, dite_eq_right h, AddressedGate.eval]
      let i : Fin D.resultCount := ⟨w.val - 1 - a, by
        have hw : w.val < 1 + 2 * a := w.isLt
        change w.val - 1 - a < a
        omega⟩
      let k : Fin F.resultCount := i.castLE (Nat.le_add_right _ _)
      change F.contents input F.depth k.val = _
      rw [← F.eval_eq_contents input k, D.parallelPair_left (b := P) rfl input i]

/-- The divisor readout is the raw integer gcd with the derivative. -/
theorem squarefreeDivisorSchedule_eval {q size degree bits : ℕ}
    (hq : 0 < q) (hs : size + 1 ≤ 2 ^ q) (hdeg : degree + degree ≤ size)
    (hd : degree < 2 ^ q) (hw : bits + degree * degree + 1 < 2 ^ q)
    (hdet : remainderDeterminantBits size (bits + degree * degree) + 1 < 2 ^ q)
    {p : ℤ[X]} (hp : p ≠ 0) (hpd : p.natDegree ≤ degree)
    (hc : ∀ i, |p.coeff i| ≤ (2 : ℤ) ^ bits) (i : Fin (2 ^ q * 2 ^ q)) :
    (squarefreeDivisorSchedule q size).circuit.eval
      (polynomialPrefixBits (p.map (Int.castRingHom (Word q)))) i =
      polynomialPrefixBits ((integerGcdPair p p.derivative size).map (Int.castRingHom
        (Word q))) i := by
  let M := parallelDegreeMask q
  let D := derivativeLeafSchedule q size 1
  let S := wordMuxSchedule (2 ^ q * 2 ^ q)
  let input := polynomialPrefixBits (p.map (Int.castRingHom (Word q)))
  have hf : signedWordFits (2 ^ q) p.leadingCoeff :=
    signedWordFits_of_abs_le (show bits + 1 < 2 ^ q by omega) (p.coeff_natDegree ▸ hc p.natDegree)
  have flag := parallelIntegerDegreeMask_eval hp hf (hpd.trans_lt hd) (0 : Fin (2 ^ q))
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents,
    squarefreeDivisorSchedule_load,
    ← S.eval_eq_contents, wordMuxSchedule_eval, flag]
  have hz : (0 : Fin (2 ^ q)).val = 0 := Fin.val_zero _
  rw [hz]
  by_cases hcst : p.natDegree = 0
  · have e : decide (0 = p.natDegree) = true := decide_eq_true hcst.symm
    rw [e, ite_eq_left rfl, integerGcdPair_derivative_constant hp (by
      have h := natDegree_derivative_le p
      omega) hcst]
  · have e : decide (0 = p.natDegree) = false := decide_eq_false (Ne.symm hcst)
    simp only [e, Bool.false_eq_true, ite_false]
    obtain ⟨a, b, e⟩ := exists_block_address i
    have he : i = polynomialPrefixAddress a b := Fin.ext e
    rw [he, polynomialPrefixBits_at, coeff_map]
    exact derivativeLeafSchedule_eval hq hs hdeg (show 1 ≤ degree by omega) hd hw hdet
      p hp (show 1 ≤ p.natDegree by omega) hpd hc a b

/-- The arithmetic bank, degree mask, and conditional readout each have compact descriptors. -/
theorem squarefreeDivisorDirectory {q size : List Bool → ℕ} (hq : UnaryFn q)
    (hs : DirectoryNat size) : LayerDirectory (fun x => squarefreeDivisorSchedule (q x)
      (size x)) := by
  let n := DirectoryNat.twoPow hq
  let a := n.mul n
  let c := DirectoryNat.constant
  let F := (derivativeLeafDirectory hq hs (c 1)).parallelPair
    ((parallelDegreeMaskDirectory hq).parallelPair (LayerDirectory.source a))
  apply F.routeInto (wordMuxDirectory a)
  intro shape layer wire hf _ hw
  let N := n.comp hf
  let A := a.comp hf
  let j := hw.sub (c 1)
  exact .branch (hw.eq (c 0)) (.copy A)
    (.branch (j.lt A) (.copy ((A.add N).add j)) (.copy (j.sub A)))

end RelativizedClasses
