import Mathlib.LinearAlgebra.Projectivization.Basic
import SchubertSandwich.FlagVarieties.Foundations.Flags.GrassmannianTransport

/-!
# Projective lines and quotient Grassmannians

The line convention for projective points agrees with the quotient convention
of the Grassmannian: a line in `K^(r+1)` has quotient rank `r`.

## Main definitions

- `projectiveGrassmannian` sends a projective line to its quotient Grassmannian point.
- `projectiveGrassmannianEquiv` is the equivalence of field-valued points.
-/

noncomputable section
namespace FlagVarieties.Foundations
open Module
variable {K : Type*} [Field K] {r : ℕ}


end FlagVarieties.Foundations
