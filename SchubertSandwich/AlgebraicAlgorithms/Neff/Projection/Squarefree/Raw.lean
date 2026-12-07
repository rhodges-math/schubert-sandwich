import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Squarefree.Divisor
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Bounds.ComposedDepth
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.BroadcastRecordReadout

/-! # The squarefree numerator at a contiguous integer coefficient boundary -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Retain the dividend directly before its integer gcd with the derivative. -/
abbrev squarefreeDivisorPair (q size : ℕ) : LayerSchedule :=
  (bitSource (2 ^ q * 2 ^ q)).parallelPair (squarefreeDivisorSchedule q size)

/-- The leading prefix is the raw, division-free squarefree Cramer numerator. -/
abbrev integerSquarefreeRawSchedule (q size : ℕ) : LayerSchedule :=
  (squarefreeDivisorPair q size).routeInto (squarefreeQuotientSchedule q size) AddressedGate.copy

private theorem squarefreeDivisorPair_load {q size degree bits : ℕ}
    (hq : 0 < q) (hs : size + 1 ≤ 2 ^ q) (hdeg : degree + degree ≤ size)
    (hd : degree < 2 ^ q) (hw : bits + degree * degree + 1 < 2 ^ q)
    (hdet : remainderDeterminantBits size (bits + degree * degree) + 1 < 2 ^ q)
    {p : ℤ[X]} (hp : p ≠ 0) (hpd : p.natDegree ≤ degree)
    (hc : ∀ i, |p.coeff i| ≤ (2 : ℤ) ^ bits) :
    let input := polynomialPrefixBits (p.map (Int.castRingHom (Word q)))
    let S := squarefreeDivisorPair q size
    (fun j : Fin (2 * (2 ^ q * 2 ^ q)) => S.contents input S.depth j.val) =
      remainderPairBits (q := q) p (integerGcdPair p p.derivative size) := by
  intro input S
  let n := 2 ^ q
  let A := bitSource (n * n)
  let B := squarefreeDivisorSchedule q size
  let r := integerGcdPair p p.derivative size
  funext j
  change S.contents input S.depth j.val =
    carryInputs input (polynomialPrefixBits (r.map (Int.castRingHom (Word q)))) j
  rw [carryInputs]
  by_cases hj : j.val < n*n
  · let i : Fin (n*n) := ⟨j.val, hj⟩
    rw [dite_eq_left (show j.val < 2 ^ q * 2 ^ q from hj)]
    change S.contents input S.depth (i.castLE (Nat.le_add_right _ B.resultCount)).val = input i
    rw [← S.eval_eq_contents, A.parallelPair_left (b := B) rfl, A.eval_eq_contents,
      bitSource_contents]
  · have hj' : j.val < 2 * (n*n) := j.isLt
    let i : Fin (n*n) := ⟨j.val - n*n, by omega⟩
    rw [dite_eq_right (show ¬ j.val < 2 ^ q * 2 ^ q from hj)]
    have e : j.val = n*n + i.val := by change j.val = n*n + (j.val - n*n); omega
    change S.contents input S.depth j.val = polynomialPrefixBits (r.map (Int.castRingHom
      (Word q))) i
    rw [e]
    change S.contents input S.depth (⟨A.resultCount + i.val, Nat.add_lt_add_left i.isLt
      A.resultCount⟩ :
        Fin S.resultCount).val = _
    rw [← S.eval_eq_contents, A.parallelPair_right (b := B) rfl]
    exact squarefreeDivisorSchedule_eval hq hs hdeg hd hw hdet hp hpd hc i


private theorem squarefreeQuotientSchedule_prefix {q size : ℕ}
    {p r : ℤ[X]} (hp : p ≠ 0) (hr : r ≠ 0) (hpd : p.natDegree + 1 ≤ size)
    (hrd : r.natDegree ≤ p.natDegree) (hs : size + 1 ≤ 2 ^ q)
    (hfp : signedWordFits (2 ^ q) p.leadingCoeff) (hfr : signedWordFits (2 ^ q) r.leadingCoeff)
    (i : Fin (2 ^ q * 2 ^ q)) :
    let N := symbolicSturmQuotient p r p.natDegree r.natDegree
    (squarefreeQuotientSchedule q size).circuit.eval (remainderPairBits (q := q) p r) i =
      polynomialPrefixBits (N.map (Int.castRingHom (Word q))) i := by
  intro N
  obtain ⟨a, b, e⟩ := exists_block_address i
  have he : i = polynomialPrefixAddress a b := Fin.ext e
  rw [he, polynomialPrefixBits_at, coeff_map]
  exact squarefreeQuotientSchedule_eval hp hr hpd hrd hs hfp hfr a b

/-- A copy route preserves the contents of the explicit packed input boundary. -/
theorem LayerSchedule.eval_copyRoute {S Q : LayerSchedule} {length : ℕ}
    (fits : Q.literalCount = length) (input : Fin S.literalCount → Bool)
    (next : Fin length → Bool) (read : (fun j : Fin length => S.contents input S.depth j.val)
      = next)
    (i : Fin Q.resultCount) :
    (S.routeInto Q AddressedGate.copy).circuit.eval input i =
      Q.circuit.eval (next ∘ Fin.cast fits) i := by
  subst length
  exact LayerSchedule.eval_routeInto (source := S) (target := Q) AddressedGate.copy input _ read i

private theorem integerSquarefreeRawSchedule_load {q size degree bits : ℕ}
    (hq : 0 < q) (hs : size + 1 ≤ 2 ^ q) (hdeg : degree + degree ≤ size)
    (hd : degree < 2 ^ q) (hw : bits + degree * degree + 1 < 2 ^ q)
    (hdet : remainderDeterminantBits size (bits + degree * degree) + 1 < 2 ^ q)
    {p : ℤ[X]} (hp : p ≠ 0) (hpd : p.natDegree ≤ degree)
    (hc : ∀ i, |p.coeff i| ≤ (2 : ℤ) ^ bits) (i : Fin (2 ^ q * 2 ^ q)) :
    let input := polynomialPrefixBits (p.map (Int.castRingHom (Word q)))
    let r := integerGcdPair p p.derivative size
    (integerSquarefreeRawSchedule q size).circuit.eval input i =
      (squarefreeQuotientSchedule q size).circuit.eval (remainderPairBits (q := q) p r) i := by
  intro input r
  let S := squarefreeDivisorPair q size
  let Q := squarefreeQuotientSchedule q size
  have read := squarefreeDivisorPair_load (q := q) (size := size) (degree := degree) (bits := bits)
    hq hs hdeg hd hw hdet hp hpd hc
  have fits : Q.literalCount = 2 * (2 ^ q * 2 ^ q) := rfl
  have run := LayerSchedule.eval_copyRoute (S := S) (Q := Q) fits input
    (remainderPairBits (q := q) p r) read i
  exact run

/-- The schedule computes the exact modular numerator for every nonzero integer polynomial. -/
theorem integerSquarefreeRawSchedule_eval {q size degree bits : ℕ}
    (hq : 0 < q) (hs : size + 1 ≤ 2 ^ q) (hdeg : degree + degree ≤ size) (hsize : degree + 1 ≤ size)
    (hd : degree < 2 ^ q) (hw : bits + degree * degree + 1 < 2 ^ q)
    (hdet : remainderDeterminantBits size (bits + degree * degree) + 1 < 2 ^ q)
    (hgcd : integerSquarefreeGcdBits size degree bits + 1 < 2 ^ q)
    {p : ℤ[X]} (hp : p ≠ 0) (hpd : p.natDegree ≤ degree)
    (hc : ∀ i, |p.coeff i| ≤ (2 : ℤ) ^ bits) (i : Fin (2 ^ q * 2 ^ q)) :
    (integerSquarefreeRawSchedule q size).circuit.eval
      (polynomialPrefixBits (p.map (Int.castRingHom (Word q)))) i =
      polynomialPrefixBits ((integerSquarefreeNumerator p size).map (Int.castRingHom
        (Word q))) i := by
  let r := integerGcdPair p p.derivative size
  obtain ⟨hr, hrd, hrc⟩ := integerSquarefreeGcd_bounds hp hdeg hpd hc
  have hfp : signedWordFits (2 ^ q) p.leadingCoeff :=
    signedWordFits_of_abs_le (show bits + 1 < 2 ^ q by omega) (p.coeff_natDegree ▸ hc p.natDegree)
  have hfr : signedWordFits (2 ^ q) r.leadingCoeff :=
    signedWordFits_of_abs_le hgcd (r.coeff_natDegree ▸ hrc r.natDegree)
  have hquot := squarefreeQuotientSchedule_prefix (q := q) (r := r) hp hr
    (Nat.add_le_add_right hpd 1 |>.trans hsize) hrd hs hfp hfr i
  exact (integerSquarefreeRawSchedule_load (q := q) (size := size) hq hs hdeg hd hw hdet hp hpd
    hc i).trans hquot

/-- Both the derivative gcd and the dynamic exact quotient have compact gate descriptors. -/
theorem integerSquarefreeRawDirectory {q size : List Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat size) :
    LayerDirectory (fun x => integerSquarefreeRawSchedule (q x) (size x)) := by
  let n := DirectoryNat.twoPow hq
  apply ((LayerDirectory.source (n.mul n)).parallelPair (squarefreeDivisorDirectory hq
    hs)).routeInto
    (squarefreeQuotientDirectory hq hs)
  intro shape layer wire hf hl hw
  exact .copy hw

end RelativizedClasses
