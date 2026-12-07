import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.CoefficientPrefixRouting
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.DensePolynomialLinearOps
import SchubertSandwich.PolynomialSystems.Elimination.ExponentialBounds

/-! # Add the Gram determinant to the active-square prefix -/

namespace RelativizedClasses

open Complexity PolynomialSystems WithinExponent
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The adder reads a strided operand and a contiguous operand from the same output layer. -/
def stationaritySumRoute (q gramBase gramCount gramStride squareBase wire : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let W := N * N
  if wire < W then
    let j := wire / N
    if j < gramCount then .copy (gramBase + (j * gramStride + wire % N))
    else .constant false
  else .copy (squareBase + (wire - W))

/-- The directory routes Gram and square coefficient bits into the stationarity sum. -/
theorem stationaritySumRoute_directory
    {q gramBase gramCount gramStride squareBase wire : List Bool → ℕ}
    (hq : UnaryFn q) (hg : DirectoryNat gramBase) (hc : DirectoryNat gramCount)
    (hd : DirectoryNat gramStride) (hs : DirectoryNat squareBase) (hi : DirectoryNat wire) :
    DirectoryGate (fun x => stationaritySumRoute (q x) (gramBase x) (gramCount x) (gramStride x)
      (squareBase x) (wire x)) := by
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  let j := hi.div N
  exact .branch (hi.lt W)
    (.branch (j.lt hc) (.copy (hg.add ((j.mul hd).add (hi.mod N)))) (.constant false))
    (.copy (hs.add (hi.sub W)))

/-- One rewire and a coefficientwise addition leave a contiguous radix prefix. -/
abbrev stationaritySumBank (source : LayerSchedule) (q gramBase gramCount gramStride
    squareBase : ℕ) :
    LayerSchedule :=
  source.routeInto (densePolynomialLinearOp q false)
    (stationaritySumRoute q gramBase gramCount gramStride squareBase)

/-- The strided Gram and square addresses give a directory for the stationarity sum bank. -/
theorem stationaritySumBankDirectory {source : List Bool → LayerSchedule}
    {q gramBase gramCount gramStride squareBase : List Bool → ℕ} (hsource : LayerDirectory source)
    (hq : UnaryFn q) (hg : DirectoryNat gramBase) (hc : DirectoryNat gramCount)
    (hd : DirectoryNat gramStride) (hs : DirectoryNat squareBase) :
    LayerDirectory (fun x => stationaritySumBank (source x) (q x) (gramBase x) (gramCount x)
      (gramStride x) (squareBase x)) := by
  apply hsource.routeInto (densePolynomialLinearOpDirectory hq false)
  intro shape layer wire hshape _ hi
  exact stationaritySumRoute_directory (hq.comp hshape) (hg.comp hshape) (hc.comp hshape)
    (hd.comp hshape) (hs.comp hshape) hi

private theorem stationaritySumRoute_pack {q gramBase gramCount gramStride squareBase : ℕ}
    (read : ℕ → Bool) (gram square : (Word q)[X])
    (hGram : ∀ i : Fin (2 ^ q * 2 ^ q),
      (coefficientPrefixRoute q gramCount gramStride i.val).eval (fun j => read (gramBase + j)) =
        polynomialPrefixBits gram i)
    (hSquare : ∀ i : Fin (2 ^ q * 2 ^ q), read (squareBase + i.val) = polynomialPrefixBits
      square i) :
    (fun i : Fin (densePolynomialLinearOp q false).literalCount =>
      (stationaritySumRoute q gramBase gramCount gramStride squareBase i.val).eval read) =
      carryInputs (polynomialPrefixBits gram) (polynomialPrefixBits square) := by
  funext i
  have hi : i.val < 2 * (2 ^ q * 2 ^ q) := i.isLt
  unfold stationaritySumRoute carryInputs
  by_cases h : i.val < 2 ^ q * 2 ^ q
  · rw [ite_eq_left h, dite_eq_left h]
    have hh := hGram ⟨i.val, h⟩
    unfold coefficientPrefixRoute at hh
    change (if i.val / 2 ^ q < gramCount then
      AddressedGate.copy (gramBase + (i.val / 2 ^ q * gramStride + i.val % 2 ^ q))
      else AddressedGate.constant false).eval read = _
    by_cases hj : i.val / 2 ^ q < gramCount
    · rw [ite_eq_left hj, AddressedGate.eval]
      rw [ite_eq_left hj, AddressedGate.eval] at hh
      exact hh
    · rw [ite_eq_right hj, AddressedGate.eval]
      rw [ite_eq_right hj, AddressedGate.eval] at hh
      exact hh
  · rw [ite_eq_right h, dite_eq_right h, AddressedGate.eval]
    exact hSquare ⟨i.val - 2 ^ q * 2 ^ q, by omega⟩

/-- Each bit of the output is the corresponding bit of the sum over the word ring. -/
theorem stationaritySumBank_prefix {source : LayerSchedule} {q gramBase gramCount gramStride
    squareBase : ℕ}
    (input : Fin source.literalCount → Bool) (gram square : (Word q)[X])
    (hGram : ∀ i : Fin (2 ^ q * 2 ^ q),
      (coefficientPrefixRoute q gramCount gramStride i.val).eval
        (fun j => source.contents input source.depth (gramBase + j)) = polynomialPrefixBits gram i)
    (hSquare : ∀ i : Fin (2 ^ q * 2 ^ q),
      source.contents input source.depth (squareBase + i.val) = polynomialPrefixBits square i)
    (wire : Fin (2 ^ q * 2 ^ q)) :
    let S := stationaritySumBank source q gramBase gramCount gramStride squareBase
    S.contents input S.depth wire.val = polynomialPrefixBits (gram + square) wire := by
  intro S
  have hRun := LayerSchedule.routeInto_contents source (densePolynomialLinearOp q false)
    (stationaritySumRoute q gramBase gramCount gramStride squareBase) input
  change S.contents input S.depth = _ at hRun
  rw [hRun, stationaritySumRoute_pack (source.contents input source.depth) gram square
    hGram hSquare]
  obtain ⟨j, bit, hwire⟩ := exists_block_address wire
  rw [show wire = polynomialPrefixAddress j bit from Fin.ext hwire, polynomialPrefixBits_at,
    ← LayerSchedule.eval_eq_contents]
  exact densePolynomialLinearOp_eval false gram square j bit

/-- Integer Gram coefficients and the active-square prefix give the radix prefix of their sum. -/
theorem stationaritySumBank_radix_prefix {source : LayerSchedule} {q vars gramBase gramStride
    squareBase : ℕ}
    (input : Fin source.literalCount → Bool) (base : ℕ) (hb : 1 < base)
    (gram square : MvPolynomial (Fin vars) ℤ) (hDegree : gram.totalDegree < base)
    (hGram : ∀ (e : Fin vars →₀ ℕ), (∀ i, e i < base) → ∀ bit : Fin (2 ^ q),
      source.contents input source.depth (gramBase + (radixExponent base e * gramStride +
        bit.val)) =
        modularBit (gram.coeff e : Word q) bit)
    (hSquare : ∀ i : Fin (2 ^ q * 2 ^ q),
      source.contents input source.depth (squareBase + i.val) =
        polynomialPrefixBits (radixWordPolynomial base square) i)
    (wire : Fin (2 ^ q * 2 ^ q)) :
    let S := stationaritySumBank source q gramBase (base ^ vars) gramStride squareBase
    S.contents input S.depth wire.val = polynomialPrefixBits (radixWordPolynomial base (gram +
      square)) wire := by
  intro S
  let H : MvPolynomial (Fin vars) ℤ →+* (Word q)[X] :=
    (Polynomial.mapRingHom (Int.castRingHom (Word q))).comp (radixPolynomial base)
  change S.contents input S.depth wire.val = polynomialPrefixBits (H (gram + square)) wire
  rw [map_add]
  exact stationaritySumBank_prefix input (H gram) (H square)
    (coefficientPrefixRoute_eval hb gram hDegree gramStride
      (fun j => source.contents input source.depth (gramBase + j)) hGram) hSquare wire

/-- The sum stage adds the convolution-free addition depth to its source. -/
theorem stationaritySumBank_depth (source : LayerSchedule) (q gramBase gramCount gramStride
    squareBase : ℕ) :
    (stationaritySumBank source q gramBase gramCount gramStride squareBase).depth =
      source.depth + (2 * q + 11) := by
  change source.depth + (1 + ((0 + (1 + (carryAdderSchedule q).depth)) + (1 + 0))) = _
  rw [carryAdder_depth]
  omega

end RelativizedClasses
