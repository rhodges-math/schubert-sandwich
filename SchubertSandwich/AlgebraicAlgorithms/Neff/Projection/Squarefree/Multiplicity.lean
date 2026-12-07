import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Squarefree.MultiplicityRaw

/-! # Exact output of the physical integer multiplicity layer -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private theorem integerMultiplicityNormFrame_load {q size degree k bits : ℕ}
    (hq : 0 < q) (hs : size + 1 ≤ 2 ^ q) (hdeg : degree + degree ≤ size) (hsize : degree + 1 ≤ size)
    (hd : degree < 2 ^ q) (hw : bits + degree * degree + 1 < 2 ^ q)
    (hdet : remainderDeterminantBits size (bits + degree * degree) + 1 < 2 ^ q)
    (htree : integerMultiplicityPrefixBits size degree bits + 1 < 2 ^ q)
    (hraw : integerMultiplicityPrefixBits size degree bits + degree*degree + 1 < 2 ^ q)
    (hrawdet : remainderDeterminantBits size (integerMultiplicityPrefixBits size degree bits
      + degree*degree)
      + 1 < 2 ^ q)
    (hrawgcd : integerSquarefreeGcdBits size degree (integerMultiplicityPrefixBits size degree bits)
      + 1 < 2 ^ q)
    {p : ℤ[X]} (hp : p ≠ 0) (hpd : p.natDegree = degree) (hk : k ≤ degree)
    (hpBits : ∀ i, |p.coeff i| ≤ (2 : ℤ) ^ bits) :
    let input := polynomialPrefixBits (p.map (Int.castRingHom (Word q)))
    let S := integerMultiplicityNormalizationFrame q size degree k
    (fun j : Fin (2 * (2 ^ q * 2 ^ q)) => S.contents input S.depth j.val) =
      remainderPairBits (q := q) p (integerDerivativeLayerNumerator p k size) := by
  intro input S
  let n := 2 ^ q
  let A := bitSource (n*n)
  let B := integerMultiplicityRawSchedule q size degree k
  let N := integerDerivativeLayerNumerator p k size
  funext j
  change S.contents input S.depth j.val =
    carryInputs input (polynomialPrefixBits (N.map (Int.castRingHom (Word q)))) j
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
    change S.contents input S.depth j.val = polynomialPrefixBits (N.map (Int.castRingHom
      (Word q))) i
    have e : j.val = n*n + i.val := by change j.val = n*n + (j.val - n*n); omega
    rw [e]
    change S.contents input S.depth (⟨A.resultCount + i.val, Nat.add_lt_add_left i.isLt
      A.resultCount⟩ :
        Fin S.resultCount).val = _
    rw [← S.eval_eq_contents, A.parallelPair_right (b := B) rfl]
    exact integerMultiplicityRawSchedule_eval hq hs hdeg hsize hd hw hdet htree hraw hrawdet hrawgcd
      hp hpd hk hpBits i

private theorem squarefreeNormalizeSchedule_prefix {q degree bits numeratorBits width : ℕ}
    (p N R : ℤ[X]) (hpd : p.natDegree = degree) (hd : degree < 2 ^ q)
    (hn : N.leadingCoeff ≠ 0) (hNd : N.natDegree < 2 ^ q)
    (hpc : ∀ i, |p.coeff i| ≤ (2 : ℤ) ^ bits)
    (hNc : ∀ i, |N.coeff i| ≤ (2 : ℤ) ^ numeratorBits)
    (hnum : numeratorBits + 1 < 2 ^ q) (sumFits : bits + numeratorBits ≤ width)
    (hdiv : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q)
    (he : ∀ i, N.leadingCoeff * R.coeff i = p.leadingCoeff * N.coeff i)
    (i : Fin (2 ^ q * 2 ^ q)) :
    (squarefreeNormalizeSchedule q width degree).circuit.eval (remainderPairBits (q := q) p N) i =
      polynomialPrefixBits (R.map (Int.castRingHom (Word q))) i := by
  have hnl : |N.leadingCoeff| ≤ (2 : ℤ) ^ numeratorBits := by
    rw [← coeff_natDegree]
    exact hNc N.natDegree
  have hfit := signedWordFits_of_abs_le hnum hnl
  have hmag : N.leadingCoeff.natAbs ≤ 2 ^ width := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat]
    exact hnl.trans (pow_le_pow_right₀ (by decide) (Nat.le_add_left _ _ |>.trans sumFits))
  have hmul (i : ℕ) : |((p.leadingCoeff * N.coeff i : ℤ) : ℝ)| ≤ (2 : ℝ) ^ width := by
    have hp' : |p.leadingCoeff| ≤ (2 : ℤ) ^ bits := by rw [← coeff_natDegree]; exact hpc _
    have h : |p.leadingCoeff * N.coeff i| ≤ (2 : ℤ) ^ width := by
      rw [abs_mul]
      refine (mul_le_mul hp' (hNc i) (abs_nonneg _) (by positivity)).trans ?_
      rw [← pow_add]
      exact pow_le_pow_right₀ (by decide) sumFits
    exact_mod_cast h
  obtain ⟨a, b, e⟩ := exists_block_address i
  have ek : i = polynomialPrefixAddress a b := Fin.ext e
  rw [ek, polynomialPrefixBits_at, coeff_map]
  have hv := squarefreeNormalizeSchedule_eval (q := q) (width := width) (p := p) (N := N)
    (R := R) (hpd.symm ▸ hd) hn hNd hfit hmag hdiv hmul he a b
  rw [hpd] at hv
  exact hv

private theorem integerDerivativeLayer_numerator_spec {p : ℤ[X]} (hp : p ≠ 0)
    {size k bits : ℕ} (hs : p.natDegree + p.natDegree ≤ size)
    (hcoeff : ∀ i, |p.coeff i| ≤ (2 : ℤ) ^ bits) :
    let N := integerDerivativeLayerNumerator p k size
    let R := integralDerivativeLayer p k
    N.leadingCoeff ≠ 0 ∧ ∀ i, N.leadingCoeff * R.coeff i = p.leadingCoeff * N.coeff i := by
  have hreal (i : ℕ) : |(p.coeff i : ℝ)| ≤ (2 : ℝ) ^ bits := by exact_mod_cast hcoeff i
  exact integerDerivativeLayer_reconstruct hp hs k bits hreal

private theorem integerMultiplicityNormalize_eval {q size degree k bits width : ℕ}
    (hdeg : degree + degree ≤ size) (hsize : degree + 1 ≤ size) (hd : degree < 2 ^ q)
    (hnum : integerMultiplicityNumeratorBits size degree bits + 1 < 2 ^ q)
    (hwidth : integerMultiplicityScaleBits size degree bits ≤ width)
    (hdiv : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q)
    {p : ℤ[X]} (hp : p ≠ 0) (hpd : p.natDegree = degree) (hk : k ≤ degree)
    (hpBits : ∀ i, |p.coeff i| ≤ (2 : ℤ) ^ bits) (i : Fin (2 ^ q * 2 ^ q)) :
    let N := integerDerivativeLayerNumerator p k size
    (squarefreeNormalizeSchedule q width degree).circuit.eval (remainderPairBits (q := q) p N) i =
      polynomialPrefixBits ((integralDerivativeLayer p k).map (Int.castRingHom (Word q))) i := by
  change (squarefreeNormalizeSchedule q width degree).circuit.eval
    (remainderPairBits (q := q) p (integerDerivativeLayerNumerator p k size)) i =
      polynomialPrefixBits ((integralDerivativeLayer p k).map (Int.castRingHom (Word q))) i
  have hps : p.natDegree + p.natDegree ≤ size := by simpa only [hpd] using hdeg
  have hx := integerDerivativeLayer_numerator_spec (size := size) (k := k) (bits :=
    bits) hp hps hpBits
  have hb := integerDerivativeLayerNumerator_bounds (size := size) (degree := degree) (bits
    := bits) (k := k)
    hp hdeg hsize hpd hk hpBits
  have hsum : bits + integerMultiplicityNumeratorBits size degree bits ≤ width := hwidth
  dsimp only at hx hb
  generalize integerDerivativeLayerNumerator p k size = N at hx hb ⊢
  generalize integralDerivativeLayer p k = R at hx ⊢
  generalize integerMultiplicityNumeratorBits size degree bits = B at hb hnum hsum
  exact squarefreeNormalizeSchedule_prefix (q := q) (degree := degree) (bits := bits)
    (numeratorBits := B) (width := width) p N R hpd hd hx.1 (hb.1.trans_lt hd) hpBits hb.2 hnum
      hsum hdiv hx.2 i

/-- Every output bit represents the integral derivative layer, including signed leading scale. -/
theorem integerMultiplicityLayerSchedule_eval {q size degree k bits width : ℕ}
    (hq : 0 < q) (hs : size + 1 ≤ 2 ^ q) (hdeg : degree + degree ≤ size) (hsize : degree + 1 ≤ size)
    (hd : degree < 2 ^ q) (hw : bits + degree * degree + 1 < 2 ^ q)
    (hdet : remainderDeterminantBits size (bits + degree * degree) + 1 < 2 ^ q)
    (htree : integerMultiplicityPrefixBits size degree bits + 1 < 2 ^ q)
    (hraw : integerMultiplicityPrefixBits size degree bits + degree*degree + 1 < 2 ^ q)
    (hrawdet : remainderDeterminantBits size (integerMultiplicityPrefixBits size degree bits
      + degree*degree)
      + 1 < 2 ^ q)
    (hrawgcd : integerSquarefreeGcdBits size degree (integerMultiplicityPrefixBits size degree bits)
      + 1 < 2 ^ q)
    (hnum : integerMultiplicityNumeratorBits size degree bits + 1 < 2 ^ q)
    (hwidth : integerMultiplicityScaleBits size degree bits ≤ width)
    (hdiv : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q)
    {p : ℤ[X]} (hp : p ≠ 0) (hpd : p.natDegree = degree) (hk : k ≤ degree)
    (hpBits : ∀ i, |p.coeff i| ≤ (2 : ℤ) ^ bits) (i : Fin (2 ^ q * 2 ^ q)) :
    (integerMultiplicityLayerSchedule q size degree k width).circuit.eval
      (polynomialPrefixBits (p.map (Int.castRingHom (Word q)))) i =
      polynomialPrefixBits ((integralDerivativeLayer p k).map (Int.castRingHom (Word q))) i := by
  let S := integerMultiplicityNormalizationFrame q size degree k
  let Q := squarefreeNormalizeSchedule q width degree
  let N := integerDerivativeLayerNumerator p k size
  let input := polynomialPrefixBits (p.map (Int.castRingHom (Word q)))
  have read := integerMultiplicityNormFrame_load (q := q) (size := size) (degree := degree)
    (k := k) (bits := bits) hq hs hdeg hsize hd hw hdet htree hraw hrawdet hrawgcd hp hpd hk hpBits
  have fits : Q.literalCount = 2 * (2 ^ q * 2 ^ q) := rfl
  have run := LayerSchedule.eval_copyRoute (S := S) (Q := Q) fits input
    (remainderPairBits (q := q) p N) read i
  exact run.trans (integerMultiplicityNormalize_eval hdeg hsize hd hnum hwidth hdiv hp hpd
    hk hpBits i)

/-- Every depth and wire-address expression is available from a compact binary degree descriptor. -/
theorem integerMultiplicityLayerDirectory {q size degree k width : List Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat size) (hd : DirectoryNat degree) (hk : DirectoryNat k)
    (hw : DirectoryNat width) :
    LayerDirectory (fun x => integerMultiplicityLayerSchedule (q x) (size x) (degree x) (k x)
      (width x)) := by
  let n := DirectoryNat.twoPow hq
  let ht := integerMultiplicityLogDepth_unary hd
  have R : LayerDirectory (fun x => integerMultiplicityRawSchedule (q x) (size x) (degree x)
    (k x)) := by
    apply (integerDerivativePrefixDirectory hq hs hk ht).routeInto (integerSquarefreeRawDirectory
      hq hs)
    intro shape layer wire hf hl hi
    exact .copy hi
  apply ((LayerDirectory.source (n.mul n)).parallelPair R).routeInto (squarefreeNormalizeDirectory
    hq hw hd)
  intro shape layer wire hf hl hi
  exact .copy hi

end RelativizedClasses
