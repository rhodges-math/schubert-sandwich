import SchubertSandwich.Paper.ConditionalDecoder.SquaredSlab.Variables
import SchubertSandwich.Paper.ConditionalDecoder.SquaredSlab.DerivativePolynomial
import SchubertSandwich.Paper.ConditionalDecoder.ShiftedSlabAtoms
import SchubertSandwich.Paper.ConditionalDecoder.SlabCanonicalFormula

/-! # The cleared elimination atoms with squared derivative tests -/

noncomputable section
namespace Sandwich
open PolynomialSystems MvPolynomial

variable {ι : Type*} {f d L : ℕ} (p : TargetRationalProgram ι) (free : ι ≃ Fin f)
local notation "A" => TargetSlabAtomLabel p d
local notation "V" => squaredSlabVars f p.size d

/-- The two derivative slots use a shared direction and select its link or bound. -/
def squaredSlabDerivativeLabel : A → Option (ι × Bool)
  | .inr (.inl (.inr (.inl item))) => some item
  | _ => none

/-- The link is an equality, and the squared bound is a nonnegative inequality. -/
def squaredSlabAtomSign (label : A) : SignTest :=
  match squaredSlabDerivativeLabel p label with
  | some (_, false) => .eq
  | _ => targetSlabAtomSign p label

/-- The existential block gains the derivative coordinates and uses the same Boolean syntax. -/
def squaredChartSlabFormula
    (q : A → MvPolynomial (Fin (V + 1)) ℤ) : RealQEFormula :=
  let order := slabAtomOrder free p
  RealQEFormula.oneExists V _ (q ∘ order.symm) (squaredSlabAtomSign p ∘ order.symm)
    (orderedSlabSyntax p order (slabEquationOrder p.size d) (slabSharedOrder free d)
      (slabNormalOrder d))

end Sandwich
