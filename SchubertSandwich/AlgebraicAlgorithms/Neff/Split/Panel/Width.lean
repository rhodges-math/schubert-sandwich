import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Panel.PolynomialOperations
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Bounds.PowerSumWidth

/-! # A uniform polynomial width for the Taylor contour panel -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

/-- Common-denominator translation needs a polynomial number of signed bits. -/
def neffTaylorShiftBits (degree polynomialBits centerBits : ℕ) : ℕ :=
  3 * degree + polynomialBits + centerBits * degree

/-- The residual sum and two products share this explicit jet width. -/
def neffTaylorJetBits (numeratorDegree denominatorDegree order numeratorBits denominatorBits
    centerBits : ℕ) :
    ℕ :=
  let count := order + 1
  let A := neffTaylorShiftBits numeratorDegree numeratorBits centerBits
  let B := neffTaylorShiftBits denominatorDegree denominatorBits centerBits
  let I := B + B
  let R := I + B + count + 1
  let S := (R + count) * order + order
  A + I + count + S + count

/-- Taylor jet intermediates fit the fixed-size convolution words through the retained degree. -/
theorem GaussianScaledPolynomial.panelJet_fits {p q : GaussianScaledPolynomial}
    {left : GaussianFraction} {pDegree qDegree pBits qBits aBits : ℕ} (order : ℕ)
    (hp : p.numerator.natDegree ≤ pDegree) (hq : q.numerator.natDegree ≤ qDegree)
    (hpf : p.FitsPrefix (pDegree + 1) pBits) (hqf : q.FitsPrefix (qDegree + 1) qBits)
    (hleft : left.Fits aBits) :
    (panelJet p q left pDegree qDegree order).FitsPrefix (order + 1)
      (neffTaylorJetBits pDegree qDegree order pBits qBits aBits) := by
  let count := order + 1
  let A := p.taylorCommonDenominator left pDegree
  let B := q.taylorCommonDenominator left qDegree
  let inv := constant (B.readCoeff 0).inv
  let one := constant (GaussianFraction.ofInt 1 0)
  have ad : A.numerator.natDegree < pDegree + 1 :=
    Nat.lt_succ_of_le (taylorCommonDenominator_natDegree_le p left pDegree)
  have bd : B.numerator.natDegree < qDegree + 1 :=
    Nat.lt_succ_of_le (taylorCommonDenominator_natDegree_le q left qDegree)
  have af := fitsPrefix_extend ad (fitsPrefix_taylorCommonDenominator hp hpf hleft) count
  have bf := fitsPrefix_extend bd (fitsPrefix_taylorCommonDenominator hq hqf hleft) count
  have ifit := fitsPrefix_constant (GaussianFraction.fits_inv (fits_readCoeff bf (Nat.zero_lt_succ
    order))) count
  have onefit : one.FitsPrefix count 0 :=
    fitsPrefix_constant (a := GaussianFraction.ofInt 1 0) (by simp [GaussianFraction.Fits,
      GaussianFraction.ofInt]) count
  have rf := fitsPrefix_add onefit (fitsPrefix_neg (fitsPrefix_mul ifit bf))
  have sf := fitsPrefix_powerSum rf order
  have jf := fitsPrefix_mul (fitsPrefix_mul af ifit) sf
  simpa only [panelJet, neffTaylorJetBits, neffTaylorShiftBits, count, Nat.zero_add, A, B,
    inv, one] using jf

/-- The integrated jet has one denominator-clearing sum over the order-many terms. -/
def neffTaylorPanelBits
    (pDegree qDegree order pBits qBits leftBits rightBits : ℕ) : ℕ :=
  let termWidth := neffTaylorJetBits pDegree qDegree order pBits qBits leftBits +
    (rightBits + leftBits + 1) * (order + 1) + (order + order)
  order + 1 + termWidth * (order + 2) + 1

/-- Each exact rational Taylor panel uses polynomial width, including the
denominator of the final finite sum. -/
theorem fractionTaylorPanel_fits {p q : GaussianScaledPolynomial} {left right : GaussianFraction}
    {pDegree qDegree pBits qBits leftBits rightBits : ℕ} (order : ℕ)
    (hp : p.numerator.natDegree ≤ pDegree) (hq : q.numerator.natDegree ≤ qDegree)
    (hpf : p.FitsPrefix (pDegree + 1) pBits) (hqf : q.FitsPrefix (qDegree + 1) qBits)
    (hleft : left.Fits leftBits) (hright : right.Fits rightBits) :
    (fractionTaylorPanel p q left right pDegree qDegree order).Fits
      (neffTaylorPanelBits pDegree qDegree order pBits qBits leftBits rightBits) := by
  let jet := GaussianScaledPolynomial.panelJet p q left pDegree qDegree order
  let step := right.add left.neg
  let term := fun j : Fin (order + 1) =>
    (jet.readCoeff j.val).mul ((step.pow (j.val + 1)).mul
      (GaussianFraction.ofInt (j.val + 1 : ℤ) 0).inv)
  let JBits := neffTaylorJetBits pDegree qDegree order pBits qBits leftBits
  let SBits := rightBits + leftBits + 1
  have lj : left.neg.Fits leftBits := by
    unfold GaussianFraction.Fits GaussianFraction.neg
    simpa only [GaussianFraction.Fits, Int.natAbs_neg] using hleft
  have hS : step.Fits SBits := GaussianFraction.fits_add hright lj
  have hJ : jet.FitsPrefix (order + 1) JBits :=
    GaussianScaledPolynomial.panelJet_fits order hp hq hpf hqf hleft
  have ht (j : Fin (order + 1)) :
      (term j).Fits (JBits + SBits * (order + 1) + (order + order)) := by
    have hI : (GaussianFraction.ofInt (j.val + 1 : ℤ) 0).Fits order := by
      have hsize : j.val + 1 ≤ 2 ^ order :=
        (Nat.succ_le_of_lt j.isLt).trans (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := order)))
      refine ⟨?_, Nat.two_pow_pos _⟩
      change ((j.val + 1 : ℤ).natAbs + 0) ≤ _
      rw [← Int.natCast_one, ← Int.natCast_add, Int.natAbs_natCast, Nat.add_zero]
      exact hsize
    have hP := GaussianFraction.fits_mono (GaussianFraction.fits_pow hS (j.val + 1))
      (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt j.isLt))
    have full := GaussianFraction.fits_mul (GaussianScaledPolynomial.fits_readCoeff hJ j.isLt)
      (GaussianFraction.fits_mul hP (GaussianFraction.fits_inv hI))
    simpa only [term, Nat.add_assoc] using full
  have h := GaussianFraction.fits_sumBank ht
  simpa only [fractionTaylorPanel, neffTaylorPanelBits, term, jet, step, JBits, SBits,
    Fintype.card_fin,
    Nat.add_assoc] using h

end PolynomialSystems
