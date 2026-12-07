import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Convolution
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.DenseExponentFrame
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.EvalDirectory
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Geometric.NumeratorFrames

/-! # Routing strided coefficient readouts to a dense radix prefix -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial Complexity
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Each word starts at its source stride. Missing words are routed as zero. -/
def coefficientPrefixRoute (q count stride wire : ℕ) : AddressedGate :=
  let size := 2 ^ q
  let index := wire / size
  if index < count then .copy (index * stride + wire % size) else .constant false

/-- The binary directory computes the route into the strided coefficient prefix. -/
theorem coefficientPrefixRoute_directory {q count stride wire : List Bool → ℕ}
    (hq : UnaryFn q) (hc : DirectoryNat count) (hs : DirectoryNat stride) (hi : DirectoryNat wire) :
    DirectoryGate (fun x => coefficientPrefixRoute (q x) (count x) (stride x) (wire x)) := by
  let size := DirectoryNat.twoPow hq
  let index := hi.div size
  exact .branch (index.lt hc) (.copy ((index.mul hs).add (hi.mod size))) (.constant false)

/-- A certified strided readout fills every bit in the radix prefix. -/
theorem coefficientPrefixRoute_eval {q n base : ℕ} (hb : 1 < base)
    (p : MvPolynomial (Fin n) ℤ) (hp : p.totalDegree < base) (stride : ℕ) (bank : ℕ → Bool)
    (hRead : ∀ (e : Fin n →₀ ℕ), (∀ i, e i < base) → ∀ bit : Fin (2 ^ q),
      bank (radixExponent base e * stride + bit.val) = modularBit (p.coeff e : Word q) bit)
    (wire : Fin (2 ^ q * 2 ^ q)) :
    (coefficientPrefixRoute q (base ^ n) stride wire.val).eval bank =
      polynomialPrefixBits (radixWordPolynomial (q := q) base p) wire := by
  obtain ⟨j, b, hwire⟩ := exists_block_address wire
  rw [show wire = polynomialPrefixAddress j b from Fin.ext hwire, polynomialPrefixBits_at]
  simp only [coefficientPrefixRoute, polynomialPrefixAddress, block_address_div j b,
    block_address_mod j b]
  by_cases hj : j.val < base ^ n
  · rw [ite_eq_left hj, AddressedGate.eval]
    let e := exponentAtAddress (n := n) base j.val
    have he : ∀ i, e i < base := exponentAtAddress_lt (by omega) _
    have hIndex : radixExponent base e = j.val :=
      radixExponent_exponentAtAddress hb (⟨j.val, hj⟩ : Fin (base ^ n))
    rw [← hIndex, radixWordPolynomial, Polynomial.coeff_map, coeff_radixPolynomial base hb
      p hp e he]
    exact hRead e he b
  · rw [ite_eq_right hj, AddressedGate.eval]
    have hDeg : (radixWordPolynomial (q := q) base p).natDegree < base ^ n :=
      Polynomial.natDegree_map_le.trans_lt (natDegree_radixPolynomial_lt base hb p hp)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hDeg.trans_le (Nat.le_of_not_gt hj))]
    simp only [modularBit, ZMod.val_zero, Nat.zero_testBit]

/-- Prepend the directional parameter to the packed coefficient prefix. -/
def projectionInputRoute (q count stride direction wire : ℕ) : AddressedGate :=
  if wire < 2 ^ q then .constant (direction.testBit wire)
  else coefficientPrefixRoute q count stride (wire - 2 ^ q)

/-- The binary directory computes each routed input of the directional projection. -/
theorem projectionInputRoute_directory {q count stride direction wire : List Bool → ℕ}
    (hq : UnaryFn q) (hc : DirectoryNat count) (hs : DirectoryNat stride)
    (hd : DirectoryNat direction) (hi : DirectoryNat wire) :
    DirectoryGate (fun x => projectionInputRoute (q x) (count x) (stride x) (direction x)
      (wire x)) :=
  .branch (hi.lt (DirectoryNat.twoPow hq)) (.test (hd.testBit hi))
    (coefficientPrefixRoute_directory hq hc hs (hi.sub (DirectoryNat.twoPow hq)))

/-- The routing gate supplies the corresponding bit of the directional polynomial evaluation
input. -/
theorem projectionInputRoute_eval {q n base : ℕ} (hb : 1 < base)
    (p : MvPolynomial (Fin n) ℤ) (hp : p.totalDegree < base)
    (stride direction : ℕ) (bank : ℕ → Bool)
    (hRead : ∀ (e : Fin n →₀ ℕ), (∀ i, e i < base) → ∀ bit : Fin (2 ^ q),
      bank (radixExponent base e * stride + bit.val) = modularBit (p.coeff e : Word q) bit)
    (wire : Fin (polynomialEvalSource q).literalCount) :
    (projectionInputRoute q (base ^ n) stride direction wire.val).eval bank =
      polynomialEvalInputs (direction : Word q) (radixWordPolynomial base p) wire := by
  unfold projectionInputRoute polynomialEvalInputs
  by_cases hi : wire.val < 2 ^ q
  · rw [ite_eq_left hi, dite_eq_left hi, AddressedGate.eval, modularBit_natCast]
  · rw [ite_eq_right hi, dite_eq_right hi]
    have hwire := wire.isLt
    change wire.val < 2 ^ q + 2 ^ q * 2 ^ q at hwire
    exact coefficientPrefixRoute_eval hb p hp stride bank hRead ⟨wire.val - 2 ^ q, by omega⟩

end RelativizedClasses
