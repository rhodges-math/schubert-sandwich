import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Factor.Moments
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Factor.PolyKit
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Bounds.FractionContourWidth

/-! # Factors layer: the word budget and its polynomial bound

`factorCap` is the common width of the moment records (`fractionSplitMoment_fits` with
`pBits = w + d`, `qBits = centerBits = w`, `slopeBits = 4d + 2`), `factorNewtonBits` the Newton
determinant width plus the rounding precision, and `factorWordBudget` collects every word
requirement of the schedule. All are bounded by a fixed power of `d + r + c + m + w + 2`. -/

namespace RelativizedClasses

open PolynomialSystems

/-- The width of every moment record. -/
def factorCap (d r c m w : ℕ) : ℕ :=
  neffFractionMomentBits (2 * d) d (factorBudget d r c m).taylorOrder (w + d) w w (4 * d + 2)
    (factorBudget d r c m).denominator (factorBudget d r c m).startBits (factorBudget d r c
      m).samples
    ((factorBudget d r c m).piPrecision + 2) (factorPiDepth d r c m)

/-- Newton determinant width plus rounding precision at the node degree. -/
def factorNewtonBits (d r c m w : ℕ) : ℕ :=
  newtonIntegerDeterminantBits d (factorCap d r c m w) + (factorBudget d r c m).roundPrecision

/-- The single word hypothesis of the Factors layer. -/
def factorWordBudget (d r c m w : ℕ) : ℕ :=
  2 * factorMomentWords d r c m + 4 * d * (2 * d + 1) + 8 * (d + 1) + (factorBudget d r c
    m).roundPrecision +
    256 * (factorNewtonBits d r c m w + 1) ^ 2 + 256

/-- The output bound: numerators and denominator of the child. -/
def factorChildBits (d r c m : ℕ) : ℕ :=
  (factorBudget d r c m).roundPrecision + r * d + d + 1

/-- The exponent of the polynomial bounds. -/
def factorPower : ℕ := 4000

/-! ## Generic power bounds of the width formulas -/

/-- The common scale bounds the Taylor shift widths by exponent `2 * a + 4`. -/
theorem shiftBits_pb {N a degree bits center : ℕ} (hN : 2 ≤ N) (h1 : degree ≤ N ^ a)
    (h2 : bits ≤ N ^ a)
    (h3 : center ≤ N ^ a) : neffTaylorShiftBits degree bits center ≤ N ^ (2 * a + 4) := by
  unfold neffTaylorShiftBits
  pb_close

/-- The common scale bounds the Taylor jet widths by exponent `3 * a + 14`. -/
theorem jetBits_pb {N a nd dd order nb db center : ℕ} (hN : 2 ≤ N) (h1 : nd ≤ N ^ a)
    (h2 : dd ≤ N ^ a)
    (h3 : order ≤ N ^ a) (h4 : nb ≤ N ^ a) (h5 : db ≤ N ^ a) (h6 : center ≤ N ^ a) :
    neffTaylorJetBits nd dd order nb db center ≤ N ^ (3 * a + 14) := by
  have hA := shiftBits_pb hN h1 h4 h6
  have hB := shiftBits_pb hN h2 h5 h6
  unfold neffTaylorJetBits
  dsimp only
  pb_close

/-- One integrated Taylor panel fits the common scale raised to `5 * a + 26`. -/
theorem panelBits_pb {N a pd qd order pb qb lb rb : ℕ} (hN : 2 ≤ N) (h1 : pd ≤ N ^ a)
    (h2 : qd ≤ N ^ a)
    (h3 : order ≤ N ^ a) (h4 : pb ≤ N ^ a) (h5 : qb ≤ N ^ a) (h6 : lb ≤ N ^ a) (h7 : rb ≤ N ^ a) :
    neffTaylorPanelBits pd qd order pb qb lb rb ≤ N ^ (5 * a + 26) := by
  have hJ := jetBits_pb hN h1 h2 h3 h4 h5 h6
  unfold neffTaylorPanelBits
  dsimp only
  pb_close

/-- The denominator-cleared fraction sum fits exponent `i + j + 3` in the common scale. -/
theorem sumBits_pb {N i j count bits : ℕ} (hN : 2 ≤ N) (h1 : count ≤ N ^ i) (h2 : bits ≤ N ^ j) :
    gaussianFractionSumBits count bits ≤ N ^ (i + j + 3) := by
  unfold gaussianFractionSumBits
  pb_close

/-- The contour moment width is bounded by a fixed power of the common scale. -/
theorem momentBits_pb {N a pd qd order pb qb cb sb den prec samples terms depth : ℕ} (hN : 2 ≤ N)
    (h1 : pd ≤ N ^ a) (h2 : qd ≤ N ^ a) (h3 : order ≤ N ^ a) (h4 : pb ≤ N ^ a) (h5 : qb ≤ N ^ a)
    (h6 : cb ≤ N ^ a) (h7 : sb ≤ N ^ a) (h8 : den ≤ N ^ a) (h9 : prec ≤ N ^ a) (h10 : samples
      ≤ N ^ a)
    (h11 : terms ≤ N ^ a) (h12 : 2 ^ depth ≤ N ^ a) :
    neffFractionMomentBits pd qd order pb qb cb sb den prec samples terms depth ≤ N ^
      (11 * a + 110) := by
  unfold neffFractionMomentBits
  dsimp only
  generalize hR : prec + (den + 1) * samples = R
  have bR : R ≤ N ^ (2 * a + 2) := by rw [← hR]; pb_close
  generalize hV : cb + R + 1 + (R + sb) + 1 = V
  have bV : V ≤ N ^ (2 * a + 6) := by rw [← hV]; pb_close
  generalize hT : max (R + (R + R)) 4 = T
  have bT : T ≤ N ^ (2 * a + 5) := by rw [← hT]; pb_close
  generalize hC : V + (T + (V + V + 1)) + 1 = C
  have bC : C ≤ N ^ (2 * a + 12) := by rw [← hC]; pb_close
  have hB := panelBits_pb hN (pb_mono (by omega) h1 (show a ≤ 2 * a + 12 by omega))
    (pb_mono (by omega) h2 (show a ≤ 2 * a + 12 by omega)) (pb_mono (by omega) h3 (show a
      ≤ 2 * a + 12 by omega))
    (pb_mono (by omega) h4 (show a ≤ 2 * a + 12 by omega)) (pb_mono (by omega) h5 (show a
      ≤ 2 * a + 12 by omega))
    bC bC
  have hs1 : samples + 1 ≤ N ^ (a + 1) := by pb_close
  have hA := sumBits_pb hN hs1 hB
  have h16 : (16 : ℕ) ≤ N ^ 4 := pb_lit hN 4 (by norm_num)
  have hM := sumBits_pb hN h16 hB
  have hpt : 9 * (2 * terms + 1) + 4 ≤ N ^ (a + 8) := by pb_close
  have hP := sumBits_pb hN h12 hpt
  pb_close

/-- Newton determinant words fit exponent `3 * a + 8` in the common scale. -/
theorem detBits_pb {N a degree bits : ℕ} (hN : 2 ≤ N) (h1 : degree ≤ N ^ a) (h2 : bits ≤ N ^ a) :
    newtonIntegerDeterminantBits degree bits ≤ N ^ (3 * a + 8) := by
  unfold newtonIntegerDeterminantBits newtonIntegerEntryBits
  dsimp only
  pb_close

/-! ## The budget fields -/

section Fields

variable {N d r c m : ℕ} (hN : 2 ≤ N) (hd : d ≤ N ^ 1) (hr : r ≤ N ^ 1) (hc : c ≤ N ^ 1)
    (hm : m ≤ N ^ 1)
include hN hd hr hc hm

omit hr hc hm in
/-- The budget denominator is at most the eighth power of the common scale. -/
theorem factorBudget_denominator_pb : (factorBudget d r c m).denominator ≤ N ^ 8 := by
  simp only [factorBudget, NeffPanelBudget.denominator]
  pb_close

omit hd hr hm in
/-- The starting coefficient width is at most the eighth power of the common scale. -/
theorem factorBudget_startBits_pb : (factorBudget d r c m).startBits ≤ N ^ 8 := by
  simp only [factorBudget, NeffPanelBudget.startBits]
  pb_close

omit hm in
/-- The sample count is bounded by the fourteenth power of the common scale. -/
theorem factorBudget_samples_pb : (factorBudget d r c m).samples ≤ N ^ 14 := by
  simp only [factorBudget, NeffPanelBudget.samples, NeffPanelBudget.denominator,
    NeffPanelBudget.startBits]
  pb_close

omit hc in
/-- The dyadic rounding precision fits the eighth power of the common scale. -/
theorem factorBudget_roundPrecision_pb : (factorBudget d r c m).roundPrecision ≤ N ^ 8 := by
  simp only [factorBudget, NeffPanelBudget.roundPrecision, NeffPanelBudget.coefficientBits]
  pb_close

omit hm in
/-- The bit budget for contour moments fits the twentieth power of the common scale. -/
theorem factorBudget_momentBits_pb : (factorBudget d r c m).momentBits ≤ N ^ 20 := by
  have h := factorBudget_samples_pb (m := m) hN hd hr hc
  simp only [factorBudget, NeffPanelBudget.momentBits, NeffPanelBudget.panelRadiusBits] at h ⊢
  pb_close

/-- The moment approximation precision fits the twenty-sixth power of the common scale. -/
theorem factorBudget_momentPrecision_pb : (factorBudget d r c m).momentPrecision ≤ N ^ 26 := by
  have h := factorBudget_momentBits_pb (m := m) hN hd hr hc
  simp only [factorBudget, NeffPanelBudget.momentPrecision, NeffPanelBudget.coefficientBits] at h ⊢
  pb_close

/-- The precision for the approximation of π fits the twenty-eighth power of the common scale. -/
theorem factorBudget_piPrecision_pb : (factorBudget d r c m).piPrecision ≤ N ^ 28 := by
  have h1 := factorBudget_momentBits_pb (m := m) hN hd hr hc
  have h2 := factorBudget_momentPrecision_pb hN hd hr hc hm
  unfold NeffPanelBudget.piPrecision
  pb_close

/-- The Taylor order fits the thirtieth power of the common scale. -/
theorem factorBudget_taylorOrder_pb : (factorBudget d r c m).taylorOrder ≤ N ^ 30 := by
  have h1 := factorBudget_samples_pb (m := m) hN hd hr hc
  have h2 := factorBudget_momentPrecision_pb hN hd hr hc hm
  have h3 := factorBudget_denominator_pb (r := r) (c := c) (m := m) hN hd
  have h4 := factorBudget_startBits_pb (d := d) (r := r) (m := m) hN hc
  unfold NeffPanelBudget.taylorOrder NeffPanelBudget.panelRadiusBits
    NeffPanelBudget.panelClearanceBits
  have h5 : (factorBudget d r c m).degree = d := rfl
  rw [h5]
  pb_close

/-- The moment word width fits the fortieth power of the common scale. -/
theorem factorMomentWords_pb : factorMomentWords d r c m ≤ N ^ 40 := by
  have h1 := factorBudget_samples_pb (m := m) hN hd hr hc
  have h2 := factorBudget_taylorOrder_pb hN hd hr hc hm
  have h3 := factorBudget_piPrecision_pb hN hd hr hc hm
  unfold factorMomentWords
  pb_close

omit hc in
/-- The rounded child width fits the twelfth power of the common scale. -/
theorem factorChildBits_pb : factorChildBits d r c m ≤ N ^ 12 := by
  have h1 := factorBudget_roundPrecision_pb (c := c) hN hd hr hm
  unfold factorChildBits
  pb_close

/-- The complete contour computation fits the five-hundredth power of the common scale. -/
theorem factorCap_pb {w : ℕ} (hw : w ≤ N ^ 1) : factorCap d r c m w ≤ N ^ 500 := by
  have hden := factorBudget_denominator_pb (r := r) (c := c) (m := m) hN hd
  have hst := factorBudget_startBits_pb (d := d) (r := r) (m := m) hN hc
  have hsa := factorBudget_samples_pb (m := m) hN hd hr hc
  have hto := factorBudget_taylorOrder_pb hN hd hr hc hm
  have hpi := factorBudget_piPrecision_pb hN hd hr hc hm
  have hpi2 : (factorBudget d r c m).piPrecision + 2 ≤ N ^ 30 := by pb_close
  have hdepth : 2 ^ factorPiDepth d r c m ≤ N ^ 33 := by
    unfold factorPiDepth
    exact pb_mono (by omega) (pb_size hN hpi2) (by omega)
  have h30 {x : ℕ} (hx : x ≤ N ^ 30) : x ≤ N ^ 33 := pb_mono (by omega) hx (by omega)
  have h2d : 2 * d ≤ N ^ 33 := by pb_close
  have hwd : w + d ≤ N ^ 33 := by pb_close
  have h4d : 4 * d + 2 ≤ N ^ 33 := by pb_close
  have hd' : d ≤ N ^ 33 := pb_mono (by omega) hd (by omega)
  have hw' : w ≤ N ^ 33 := pb_mono (by omega) hw (by omega)
  have h := momentBits_pb hN h2d hd' (h30 hto) hwd hw' hw' h4d (pb_mono (e := 33) (by omega)
    hden (by omega))
    (pb_mono (e := 33) (by omega) hst (by omega)) (pb_mono (e := 33) (by omega) hsa (by omega))
      (h30 hpi2) hdepth
  unfold factorCap
  exact pb_mono (by omega) h (by omega)

/-- The Newton stage width fits exponent 1600 in the common scale. -/
theorem factorNewtonBits_pb {w : ℕ} (hw : w ≤ N ^ 1) : factorNewtonBits d r c m w ≤ N ^ 1600 := by
  have hcap := factorCap_pb hN hd hr hc hm hw
  have hd' : d ≤ N ^ 500 := pb_mono (by omega) hd (by omega)
  have h := detBits_pb hN hd' hcap
  have hp := factorBudget_roundPrecision_pb (c := c) hN hd hr hm
  unfold factorNewtonBits
  pb_close

/-- The combined contour and Newton word budget fits the common exponent for a factor. -/
theorem factorWordBudget_pb {w : ℕ} (hw : w ≤ N ^ 1) : factorWordBudget d r c m w ≤ N ^
    factorPower := by
  have h1 := factorMomentWords_pb hN hd hr hc hm
  have h2 := factorNewtonBits_pb hN hd hr hc hm hw
  have h3 := factorBudget_roundPrecision_pb (c := c) hN hd hr hm
  unfold factorWordBudget factorPower
  pb_close

end Fields

/-- The combined factor budget is polynomial in the sum of its parameters and input width. -/
theorem factorWordBudget_le (d r c m w : ℕ) :
    factorWordBudget d r c m w ≤ 1 * (d + r + c + m + w + 2) ^ factorPower := by
  rw [one_mul]
  have hN : 2 ≤ d + r + c + m + w + 2 := by omega
  have hv {x : ℕ} (hx : x ≤ d + r + c + m + w + 2) : x ≤ (d + r + c + m + w + 2) ^ 1 := by
    rw [pow_one]; exact hx
  exact factorWordBudget_pb hN (hv (by omega)) (hv (by omega)) (hv (by omega)) (hv (by omega))
    (hv (by omega))

/-- The child width is polynomial in the split parameters alone. -/
theorem factorChildBits_le (d r c m : ℕ) :
    factorChildBits d r c m ≤ 1 * (d + r + c + m + 2) ^ factorPower := by
  rw [one_mul]
  have hN : 2 ≤ d + r + c + m + 2 := by omega
  have hv {x : ℕ} (hx : x ≤ d + r + c + m + 2) : x ≤ (d + r + c + m + 2) ^ 1 := by
    rw [pow_one]; exact hx
  exact pb_mono (by omega) (factorChildBits_pb (c := c) hN (hv (by omega)) (hv (by omega))
    (hv (by omega)))
    (by unfold factorPower; omega)

end RelativizedClasses
