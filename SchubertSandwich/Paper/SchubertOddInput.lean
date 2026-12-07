import SchubertSandwich.Paper.SchubertInput
import SchubertSandwich.RelativizedClasses.Parity

/-! # The parity language of Schubert coefficients -/

noncomputable section

namespace Sandwich

open Complexity Encodings

/-- Accept precisely the binary Schubert inputs with odd coefficient. -/
def schubertOdd : Language := {code | Odd (schubert code)}

end Sandwich
