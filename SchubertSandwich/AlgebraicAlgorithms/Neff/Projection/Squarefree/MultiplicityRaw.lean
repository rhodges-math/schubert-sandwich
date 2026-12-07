import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Squarefree.Raw
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Squarefree.Normalize
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Squarefree.Bound
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Integer.DerivPrefixSched

/-! # One exact integral squarefree multiplicity layer -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private theorem integerDerivativePrefixFactor_bounds {p : ℤ[X]} (hp : p ≠ 0)
    {size degree bits k : ℕ} (hs : degree + degree ≤ size) (hdegree : p.natDegree = degree)
    (hk : k ≤ degree) (hc : ∀ i, |p.coeff i| ≤ (2 : ℤ) ^ bits) :
    let R := integerDerivativePrefixFactor p k size
    R ≠ 0 ∧ R.natDegree ≤ degree ∧
      (∀ i, |R.coeff i| ≤ (2 : ℤ) ^ integerMultiplicityPrefixBits size degree bits) := by
  intro R
  let t := degree.log2 + 1
  let values := integerDerivativePrefixLeaf p k size
  have hleaf (j : ℕ) := integerDerivativePrefixLeaf_bounds hp hs hdegree.le hc k j
    (hk.trans hdegree.ge)
  let z : Fin (2 ^ t) := ⟨0, Nat.two_pow_pos t⟩
  have h := integerGcdBankValue_bounds (t := t) (width := remainderNumeratorBits size (bits +
    degree * degree))
    (fun j => values j.val) hs
    (fun j => (hleaf j.val).1) (fun j => (hleaf j.val).2.1) (fun j => (hleaf j.val).2.2) t z
  have he := integerGcdBankValue_eq_tree (size := size) values t z (by change (0+1)*2^t ≤ 2^t; simp)
  have e : integerGcdTree size values t z.val = R := by
    change integerGcdTree size values t 0 = integerGcdTree size values (p.natDegree.log2+1) 0
    rw [hdegree]
  rw [he, e] at h
  exact h

private theorem squarefreeNumerator_bound {P : ℤ[X]} (hp : P ≠ 0)
    {size degree bits : ℕ} (hs : degree + degree ≤ size) (hsize : degree + 1 ≤ size)
    (hd : P.natDegree ≤ degree) (hc : ∀ i, |P.coeff i| ≤ (2 : ℤ) ^ bits) :
    let N := integerSquarefreeNumerator P size
    N.natDegree ≤ degree ∧ ∀ i, |N.coeff i| ≤ (2 : ℤ) ^
      remainderDeterminantBits size (bits + integerSquarefreeGcdBits size degree bits) := by
  intro N
  let G := integerSquarefreeGcdBits size degree bits
  let r := integerGcdPair P P.derivative size
  obtain ⟨_, _, hrc⟩ := integerSquarefreeGcd_bounds hp hs hd hc
  have eq : N = symbolicSturmQuotient P r P.natDegree r.natDegree := rfl
  rw [eq]
  refine ⟨(integerCramerNumerator_degree P r).trans hd, fun i => ?_⟩
  have hleft (j : ℕ) : |P.coeff j| ≤ (2 : ℤ) ^ (bits + G) :=
    (hc j).trans (pow_le_pow_right₀ (by decide) (Nat.le_add_right _ _))
  have hright (j : ℕ) : |r.coeff j| ≤ (2 : ℤ) ^ (bits + G) :=
    (hrc j).trans (pow_le_pow_right₀ (by decide) (Nat.le_add_left _ _))
  have hsize' : P.natDegree + 1 ≤ size := (Nat.add_le_add_right hd 1).trans hsize
  exact integerCramerNumerator_coeff_bound (p := P) (r := r) (size := size) (bits := bits + G)
    hsize' hleft hright i

/-- The prefix reduction and Cramer determinants preserve the common degree and height limits. -/
theorem integerDerivativeLayerNumerator_bounds {p : ℤ[X]} (hp : p ≠ 0)
    {size degree bits k : ℕ} (hs : degree + degree ≤ size) (hsize : degree + 1 ≤ size)
    (hdegree : p.natDegree = degree) (hk : k ≤ degree) (hc : ∀ i, |p.coeff i| ≤ (2 : ℤ) ^ bits) :
    let N := integerDerivativeLayerNumerator p k size
    N.natDegree ≤ degree ∧ ∀ i, |N.coeff i| ≤ (2 : ℤ) ^ integerMultiplicityNumeratorBits size
      degree bits := by
  intro N
  let P := integerDerivativePrefixFactor p k size
  let B := integerMultiplicityPrefixBits size degree bits
  obtain ⟨hP, hd, hPcoeff⟩ := integerDerivativePrefixFactor_bounds (size := size) (k :=
    k) hp hs hdegree hk hc
  have hN : N = integerSquarefreeNumerator P size := rfl
  have hBits : integerMultiplicityNumeratorBits size degree bits =
      remainderDeterminantBits size (B + integerSquarefreeGcdBits size degree B) := rfl
  rw [hN, hBits]
  exact squarefreeNumerator_bound (P := P) (size := size) (degree := degree) (bits := B) hP hs
    hsize hd hPcoeff

/-- The derivative prefix and its last Cramer quotient compute an exact integer numerator. -/
abbrev integerMultiplicityRawSchedule (q size degree k : ℕ) : LayerSchedule :=
  (integerDerivativePrefixSchedule q size k (degree.log2+1)).routeInto
    (integerSquarefreeRawSchedule q size) AddressedGate.copy

/-- Preserve the original coefficient prefix alongside the squarefree numerator. -/
abbrev integerMultiplicityNormalizationFrame (q size degree k : ℕ) : LayerSchedule :=
  (bitSource (2 ^ q * 2 ^ q)).parallelPair (integerMultiplicityRawSchedule q size degree k)

/-- Emit the bounded integral factor of roots of multiplicity at least k. -/
abbrev integerMultiplicityLayerSchedule (q size degree k width : ℕ) : LayerSchedule :=
  (integerMultiplicityNormalizationFrame q size degree k).routeInto
    (squarefreeNormalizeSchedule q width degree) AddressedGate.copy

/-- Under the determinant and coefficient margins, the circuit returns the modular numerator of the
specified multiplicity layer. -/
theorem integerMultiplicityRawSchedule_eval {q size degree k bits : ℕ}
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
    (hpBits : ∀ i, |p.coeff i| ≤ (2 : ℤ) ^ bits) (i : Fin (2 ^ q * 2 ^ q)) :
    (integerMultiplicityRawSchedule q size degree k).circuit.eval
      (polynomialPrefixBits (p.map (Int.castRingHom (Word q)))) i =
        polynomialPrefixBits ((integerDerivativeLayerNumerator p k size).map (Int.castRingHom
          (Word q))) i := by
  let S := integerDerivativePrefixSchedule q size k (degree.log2+1)
  let Q := integerSquarefreeRawSchedule q size
  let R := integerDerivativePrefixFactor p k size
  let input := polynomialPrefixBits (p.map (Int.castRingHom (Word q)))
  have loaded : (fun j : Fin (2 ^ q * 2 ^ q) => S.contents input S.depth j.val) =
      polynomialPrefixBits (R.map (Int.castRingHom (Word q))) := by
    funext j
    rw [← S.eval_eq_contents input j]
    have h := integerDerivativePrefixSchedule_eval (t := degree.log2 + 1) hq hs hdeg hd hw
      hdet htree
      p hp (hk.trans hpd.ge) hpd.le hpBits j
    have hR : integerGcdTree size (integerDerivativePrefixLeaf p k size) (degree.log2 + 1) 0
      = R := by
      change _ = integerDerivativePrefixFactor p k size
      unfold integerDerivativePrefixFactor
      rw [hpd]
    exact h.trans (congrArg (fun P => polynomialPrefixBits (P.map (Int.castRingHom (Word q))) j) hR)
  obtain ⟨hRn, hRd, hRc⟩ := integerDerivativePrefixFactor_bounds (size := size) (k := k) hp
    hdeg hpd hk hpBits
  have fits : Q.literalCount = 2 ^ q * 2 ^ q := rfl
  have run := LayerSchedule.eval_copyRoute (S := S) (Q := Q) fits input
    (polynomialPrefixBits (R.map (Int.castRingHom (Word q)))) loaded i
  have quotient := integerSquarefreeRawSchedule_eval (p := R) (bits := integerMultiplicityPrefixBits
    size degree bits)
    hq hs hdeg hsize hd hraw hrawdet hrawgcd hRn hRd hRc i
  exact run.trans quotient

end RelativizedClasses
