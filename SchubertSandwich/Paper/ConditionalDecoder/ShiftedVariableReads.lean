import SchubertSandwich.PolynomialSystems.DecoderEncoding.ShiftedCoefficientReads
import SchubertSandwich.Paper.ConditionalDecoder.SlabMonomialReads

/-! # A polynomial body and a separately shifted variable -/

noncomputable section

namespace PolynomialSystems

open MvPolynomial

/-- Read a specially shifted variable or a coefficient of the commonly shifted body. -/
def shiftedVariableCoefficient {ν : Type*} [DecidableEq ν] (body : MvPolynomial ν ℤ)
    (shift : ℕ) (i : ν) (special : ShiftedCoefficient) (e : ν →₀ ℕ) : ShiftedCoefficient :=
  if Finsupp.single i 1 = e then special else ⟨body.coeff e, shift⟩

end PolynomialSystems

namespace Sandwich

open MvPolynomial PolynomialSystems

variable {ι ν : Type*} {d : ℕ} (p : TargetRationalProgram ι)

/-- The relation between the pivot and the interval endpoint uses two independent shifts. -/
def slabOutputCoefficient [DecidableEq ν] (wire : TargetSlabWires (d := d) p → ν)
    (terminal : ν) (out : Fin d → Fin p.size) (b L : ℕ) (pivot : Fin d)
    (e : ν →₀ ℕ) : ShiftedCoefficient :=
  shiftedVariableCoefficient (X (wire (.inr (out pivot))) - X terminal)
    (b * slabShiftBudget d L) (wire (.inl (.inr (.inr pivot))))
    ⟨1, b * (slabShiftBudget d L - targetRadiusExponent d L)⟩ e

end Sandwich
