import SchubertSandwich.PolynomialSystems.DecoderEncoding.QELiteralAddress
import SchubertSandwich.Paper.ConditionalDecoder.SlabRealFormula
import SchubertSandwich.Paper.ConditionalDecoder.SlabPrefixReads

/-! # The prefix coefficient bits in Renegar's literal word -/

noncomputable section

namespace PolynomialSystems

open MvPolynomial

local notation "monomialAt" => PolynomialSystems.denseMonomial

end PolynomialSystems

namespace Sandwich

open PolynomialSystems

variable {ι : Type*} [Fintype ι] {d L : ℕ} (p : TargetRationalProgram ι)

end Sandwich
