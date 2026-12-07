import SchubertSandwich.Paper.ConditionalEndpointFormula
import SchubertSandwich.Paper.ConditionalDecoder.IntegralGateBounds

/-! # Bit widths of the input to endpoint elimination -/

namespace Sandwich

open MvPolynomial PolynomialSystems

private theorem endpointConstantNumerator_le {d L b start : ℕ} (hs : start ≤ L)
    (a : Fin L → Bool) (m : Fin d → Fin (targetRadiusExponent d L + 1)) (pivot : Fin d)
    (hMidpoint : ∀ i : Fin d, targetPrefix b (targetCoordinateNumber i) start a ≤ 1)
    (c : EndpointSlabConstant d) : c.numerator b start a m ≤ 3 * endpointDenominator b d L := by
  let τ := encodedTargetRadius b d L
  have hτ : 0 < τ := pow_pos (targetRadix_pos b) _
  have base : targetRadix b ≤ 1 := by simpa [targetRadix] using targetRadix_antitone b.zero_le
  have power (k : ℕ) : targetRadix b ^ k ≤ 1 := pow_le_one₀ (targetRadix_pos _).le base
  have hvalue : c.value (targetPrefixSlab b start a m pivot) τ ≤ 3 := by
    cases c with
    | midpoint i => exact (hMidpoint i).trans (by norm_num)
    | halfLength i => exact (mul_le_mul_of_nonneg_left (power _) (by norm_num)).trans_eq (mul_one _)
    | lower i =>
        simp only [EndpointSlabConstant.value, targetPrefixSlab]
        split
        · exact (power _).trans (by norm_num)
        · norm_num
    | upper i => exact (power _).trans (by norm_num)
    | tolerance => exact (power (targetRadiusExponent d L)).trans (by norm_num)
  have hden : (endpointDenominator b d L : ℝ) * τ = 1 := by
    rw [endpointDenominator_value]
    exact inv_mul_cancel₀ hτ.ne'
  have h : (c.numerator b start a m : ℝ) ≤ 3 * (endpointDenominator b d L : ℝ) := by
    apply (mul_le_mul_iff_right₀ hτ).mp
    rw [mul_comm τ (c.numerator b start a m : ℝ),
      mul_comm τ (3 * (endpointDenominator b d L : ℝ))]
    rw [c.numerator_value hs a m pivot, mul_assoc, hden, mul_one]
    exact hvalue
  exact_mod_cast h

variable {ι : Type*} {d : ℕ} (p : TargetRationalProgram ι)

local notation "W" => EndpointSlabWires p d

private theorem endpointSlabAtom_magnitude (literals : Fin p.size → ℚ) {bits : ℕ}
    (hl : ∀ i r, p.gate i = .constant r →
      (literals i).num.natAbs.size + (literals i).den.size ≤ bits)
    (lo : ι → ℤ) (hlo : ∀ i, (lo i).natAbs ≤ 1)
    (out : Fin d → Fin p.size) (Dout : Fin d → ι → Fin p.size) (pivot : Fin d) (full : Bool)
    (label : TargetSlabAtomLabel p d) :
    CoeffMagnitudeLe (endpointSlabAtom p literals lo out Dout pivot full label)
      (max (d + 3) (3 * 2 ^ bits)) := by
  classical
  let coord := CoeffMagnitudeLe.coordinate (σ := W)
  let sq := CoeffMagnitudeLe.square (σ := W)
  let constant := CoeffMagnitudeLe.constant (σ := W)
  let prod := CoeffMagnitudeLe.variables_mul (σ := W)
  have one : CoeffMagnitudeLe (1 : MvPolynomial W ℤ) 1 := constant 1
  rcases label with ⟨⟨i, negative⟩, gate | (_ | j)⟩ |
    ((⟨j, upper⟩ | (⟨j, upper⟩ | ⟨i, side⟩)) | ⟨⟩)
  · exact ((p.integralEquation_coeff_le literals hl Sum.inl gate).rename _
      Sum.inl_injective).mono (le_max_right _ _)
  · have hsign : (if negative then (-1 : ℤ) else 1).natAbs ≤ 1 := by cases negative <;> decide
    exact ((coord _).sub ((constant _).mono hsign)).mono ((by omega : 1 + 1 ≤ d + 3).trans
      (le_max_left _ _))
  · by_cases h : j = pivot
    · simp [endpointSlabAtom, h, CoeffMagnitudeLe]
    · rw [endpointSlabAtom, ite_eq_right h]
      exact ((coord _).sub ((coord _).add (prod _ _))).mono
        ((Nat.le_add_left _ _).trans (le_max_left _ _))
  · cases upper
    · exact ((coord _).sub ((constant (lo j)).mono (hlo j))).mono
        ((by omega : 1 + 1 ≤ d + 3).trans (le_max_left _ _))
    · exact (one.sub (coord _)).mono ((by omega : 1 + 1 ≤ d + 3).trans (le_max_left _ _))
  · cases upper
    · have row : CoeffMagnitudeLe (rename Sum.inl (integralSlabRow p Dout j) :
          MvPolynomial W ℤ) d := by
        simp only [integralSlabRow, map_sum, map_mul, rename_X]
        simpa using CoeffMagnitudeLe.sum Finset.univ
          (fun i : Fin d => X (.inl (.inl (.inr (.inl i)))) * X (.inl (.inr (Dout i j))))
          (fun _ => 1) (fun _ _ => prod _ _)
      exact ((coord _).sub row).mono ((by omega : 1 + d ≤ d + 3).trans (le_max_left _ _))
    · have hfull : (if full then (d : ℤ) else 0).natAbs ≤ d := by cases full <;> simp
      have hor := ((sq (.inr (.inr (.inl .tolerance)))).mul_constant
        (if full then (d : ℤ) else 0)).sub (sq (.inr (.inl j)))
      apply hor.mono
      rw [Nat.mul_one]
      exact (Nat.add_le_add_right hfull 1).trans
        ((by omega : d + 1 ≤ d + 3).trans (le_max_left _ _))
  · refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun _ => ?_) k) side
    · exact ((sq _).sub (sq _)).mono ((by omega : 1 + 1 ≤ d + 3).trans (le_max_left _ _))
    · exact ((sq _).sub (sq _)).mono ((by omega : 1 + 1 ≤ d + 3).trans (le_max_left _ _))
    · exact (one.sub (sq _)).mono ((by omega : 1 + 1 ≤ d + 3).trans (le_max_left _ _))
  · exact (((coord _).add (prod _ _)).sub (coord _)).mono
      ((Nat.le_add_left _ _).trans (le_max_left _ _))

/-- A common bit width for the short chart coefficients and the dyadic constants. -/
def endpointCoefficientWidth (b d L gateBits : ℕ) : ℕ :=
  max gateBits (b * targetRadiusExponent d L) + (d + 5).size + 1

/-- All polynomial tests fit the common width, which depends linearly on `L`. -/
theorem endpointEliminationFormula_fits {f L : ℕ} (free : ι ≃ Fin f)
    (literals : Fin p.size → ℚ) {bits : ℕ}
    (hl : ∀ i r, p.gate i = .constant r → r = literals i ∧
      (literals i).num.natAbs.size + (literals i).den.size ≤ bits)
    (lo : ι → ℤ) (hlo : ∀ i, (lo i).natAbs ≤ 1)
    (out : Fin d → Fin p.size) (Dout : Fin d → ι → Fin p.size) (pivot : Fin d) (full : Bool)
    (b start : ℕ) (hs : start ≤ L) (a : Fin L → Bool)
    (ha : ∀ i : Fin d, targetPrefix b (targetCoordinateNumber i) start a ≤ 1)
    (m : Fin d → Fin (targetRadiusExponent d L + 1)) :
    (endpointEliminationFormula p free literals lo out Dout pivot full b start a m).Fits
      2 (endpointCoefficientWidth b d L bits) := by
  refine ⟨endpointEliminationFormula_degree p free literals (fun i r h => (hl i r h).1)
    lo out Dout pivot full b start a m, ?_⟩
  intro i term
  let base := max bits (b * targetRadiusExponent d L)
  let order := endpointSlabWireOrder (d := d) p free
  let tag := (endpointSlabAtomOrder (d := d) p free).symm i
  let P := endpointPolynomial p literals lo out Dout pivot full b start a m tag
  have hbig : CoeffMagnitudeLe P ((d + 5) * 2 ^ base) := by
    cases htag : tag with
    | inl c =>
        have hc := endpointConstantNumerator_le hs a m pivot ha c
        have hD : endpointDenominator b d L ≤ 2 ^ base :=
          Nat.pow_le_pow_right (by decide) (le_max_right _ _)
        simp only [P, htag, endpointPolynomial, EndpointSlabConstant.equation]
        refine ((CoeffMagnitudeLe.constant _).sub
          ((CoeffMagnitudeLe.coordinate _).mul_constant _)).mono ?_
        simp only [Int.natAbs_natCast, Nat.mul_one]
        calc
          _ ≤ 4 * endpointDenominator b d L := by omega
          _ ≤ (d + 5) * 2 ^ base := Nat.mul_le_mul (by omega) hD
    | inr atom =>
        simp only [P, htag, endpointPolynomial]
        apply (endpointSlabAtom_magnitude p literals (fun i r h => (hl i r h).2) lo hlo
          out Dout pivot full atom).mono
        apply max_le
        · exact (show d + 3 ≤ (d + 5) * 1 by omega).trans
            (Nat.mul_le_mul_left (d + 5) (Nat.two_pow_pos base))
        · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  change integerMagnitudeWidth ((rename order P).coeff term) ≤ _
  apply (hbig.rename order order.injective).width_le (by unfold endpointCoefficientWidth; omega)
    _ term
  have hd := Nat.lt_size_self (d + 5)
  calc
    (d + 5) * 2 ^ base < 2 ^ (d + 5).size * 2 ^ base :=
      Nat.mul_lt_mul_of_pos_right hd (Nat.two_pow_pos base)
    _ ≤ 2 ^ endpointCoefficientWidth b d L bits := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      change (d + 5).size + base ≤ base + (d + 5).size + 1
      omega

end Sandwich
