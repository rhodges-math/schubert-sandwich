import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedLayout
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.Chart.HasseCoefficients
import SchubertSandwich.AlgebraicAlgorithms.Algebra.UnaryExponentDirectory

/-! # Separate the parameter and base digits before symbolic Sturm arithmetic -/

namespace RelativizedClasses

open Complexity PolynomialSystems MvPolynomial Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Recover a coefficient of the chart parameter polynomial from its flattened radix prefix. -/
def sturmUnflattenGate (q base vars offset degree wire : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let index := wire / N
  if degree < base ∧ index < base ^ vars then
    .copy (offset + ((degree + base * index) * N + wire % N))
  else .constant false

/-- The gate that reads a coefficient at its multidimensional radix address is polynomial-time
computable. -/
theorem sturmUnflattenGate_directory {q base vars offset degree wire : List Bool → ℕ}
    (hq : UnaryFn q) (hb : DirectoryNat base) (hv : UnaryFn vars) (ho : DirectoryNat offset)
    (hd : DirectoryNat degree) (hw : DirectoryNat wire) :
    DirectoryGate (fun x => sturmUnflattenGate (q x) (base x) (vars x) (offset x) (degree x)
      (wire x)) := by
  let N := DirectoryNat.twoPow hq
  let index := hw.div N
  exact .branch ((hd.lt hb).and (index.lt (DirectoryNat.powUnary hb hv)))
    (.copy (ho.add (((hd.add (hb.mul index)).mul N).add (hw.mod N)))) (.constant false)

/-- Low-degree and zero-padded words all agree with the separate coefficient polynomial. -/
theorem sturmUnflattenGate_read {q base vars offset : ℕ} (hb : 1 < base)
    (hRoom : base ^ (vars + 1) ≤ 2 ^ q)
    (p : Polynomial (MvPolynomial (Fin vars) ℤ)) (hp : (flattenUnivariate vars p).totalDegree
      < base)
    (hDegree : p.natDegree < base) (hCoeff : ∀ j, (p.coeff j).totalDegree < base)
    (read : ℕ → Bool)
    (hRead : ∀ bit : Fin (2 ^ q * 2 ^ q), read (offset + bit.val) =
      polynomialPrefixBits (radixWordPolynomial base (flattenUnivariate vars p)) bit)
    (degree : ℕ) (wire : Fin (2 ^ q * 2 ^ q)) :
    (sturmUnflattenGate q base vars offset degree wire.val).eval read =
      polynomialPrefixBits (radixWordPolynomial base (p.coeff degree)) wire := by
  obtain ⟨j, b, hjb⟩ := exists_block_address wire
  have hw : wire = polynomialPrefixAddress j b := Fin.ext hjb
  rw [hw, polynomialPrefixBits_at, Polynomial.coeff_map]
  simp only [sturmUnflattenGate, polynomialPrefixAddress, block_address_div j b,
    block_address_mod j b]
  by_cases hd : degree < base
  · by_cases hj : j.val < base ^ vars
    · rw [ite_eq_left ⟨hd, hj⟩, AddressedGate.eval]
      let e := exponentAtAddress (n := vars) base j.val
      have he : ∀ i, e i < base := exponentAtAddress_lt (by omega) _
      have hIndex : radixExponent base e = j.val := radixExponent_exponentAtAddress hb ⟨j.val, hj⟩
      have hCons (i : Fin (vars + 1)) : e.cons degree i < base := Fin.cases hd he i
      let k : Fin (2 ^ q) := ⟨radixExponent base (e.cons degree), (radixExponent_lt hb _
        hCons).trans_le hRoom⟩
      have h := hRead (polynomialPrefixAddress k b)
      rw [polynomialPrefixBits_at, Polynomial.coeff_map] at h
      change _ = modularBit ((radixPolynomial base (flattenUnivariate vars p)).coeff
        (radixExponent base (e.cons degree)) : Word q) b at h
      rw [coeff_radixPolynomial base hb _ hp _ hCons, flattenUnivariate_coeff] at h
      rw [← hIndex, coeff_radixPolynomial base hb _ (hCoeff degree) _ he]
      simpa only [polynomialPrefixAddress, k, radixExponent_cons, Int.coe_castRingHom] using h
    · rw [ite_eq_right (fun h => hj h.2), AddressedGate.eval,
        Polynomial.coeff_eq_zero_of_natDegree_lt
          ((natDegree_radixPolynomial_lt base hb _ (hCoeff degree)).trans_le (Nat.le_of_not_gt hj))]
      simp only [Int.coe_castRingHom, Int.cast_zero, modularBit, ZMod.val_zero, Nat.zero_testBit]
  · rw [ite_eq_right (fun h => hd h.1), AddressedGate.eval,
      Polynomial.coeff_eq_zero_of_natDegree_lt (hDegree.trans_le (Nat.le_of_not_gt hd))]
    simp only [map_zero, Polynomial.coeff_zero, modularBit, ZMod.val_zero, Nat.zero_testBit]

end RelativizedClasses
