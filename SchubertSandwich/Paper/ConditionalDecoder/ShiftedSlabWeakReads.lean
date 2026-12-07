import SchubertSandwich.Paper.ConditionalDecoder.ShiftedSlabAtoms
import SchubertSandwich.PolynomialSystems.DecoderEncoding.ShiftedCoefficientReads

/-! # The compact value of each cleared slab inequality coefficient -/

noncomputable section

namespace Sandwich

open MvPolynomial PolynomialSystems

variable {ι ν : Type*} {d L : ℕ} (p : TargetRationalProgram ι)

local notation "W" => TargetSlabWires (d := d) p

/-- A weak inequality has one compact constant term and a body with a common shift. -/
def shiftedSlabWeakForm (wire : W → ν) (lo : ι → ℤ)
    (Dout : Fin d → ι → Fin p.size) (b : ℕ)
    (m : Fin d → Fin (targetRadiusExponent d L + 1)) :
    TargetSlabWeakIndex ι d → ShiftedCoefficient × MvPolynomial ν ℤ
  | .inl (j, upper) => if upper then
      (⟨1, b * slabShiftBudget d L⟩, -X (wire (.inl (.inl j))))
    else (⟨-lo j, b * slabShiftBudget d L⟩, X (wire (.inl (.inl j))))
  | .inr (.inl (j, upper)) =>
    (⟨d, b * (slabShiftBudget d L - targetRadiusExponent d L)⟩,
      if upper then -rename wire (integralSlabRow p Dout j)
        else rename wire (integralSlabRow p Dout j))
  | .inr (.inr (i, k)) =>
    let normal := X (wire (.inl (.inr (.inl i))))
    let slack := X (wire (.inl (.inr (.inr i))))
    Fin.cases
      (if (m i).val < targetRadiusExponent d L then
        ⟨-1, b * (slabShiftBudget d L - 2 * ((m i).val + 1))⟩ else ⟨0, 0⟩, normal ^ 2)
      (fun k => Fin.cases
        (⟨1, b * (slabShiftBudget d L - 2 * (m i).val)⟩, -(normal ^ 2))
        (fun _ => (⟨1, b * slabShiftBudget d L⟩, -(slack ^ 2))) k) k

private theorem integralSlabRow_constant (Dout : Fin d → ι → Fin p.size) (j : ι) :
    constantCoeff (integralSlabRow p Dout j) = 0 := by
  simp [integralSlabRow]

/-- The magnitude of a coefficient is obtained from a short mantissa and one shift. -/
def shiftedSlabWeakCoefficient (wire : W → ν) (lo : ι → ℤ)
    (Dout : Fin d → ι → Fin p.size) (b : ℕ)
    (m : Fin d → Fin (targetRadiusExponent d L + 1)) (r : TargetSlabWeakIndex ι d)
    (e : ν →₀ ℕ) : ShiftedCoefficient := by
  classical
  let f := shiftedSlabWeakForm p wire lo Dout b m r
  exact if e = 0 then f.1 else ⟨f.2.coeff e, b * slabShiftBudget d L⟩

end Sandwich
