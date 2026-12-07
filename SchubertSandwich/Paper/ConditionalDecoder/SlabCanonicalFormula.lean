import SchubertSandwich.Paper.ConditionalDecoder.SlabAtomAddress
import SchubertSandwich.Paper.ConditionalDecoder.SlabSyntaxLiterals
import SchubertSandwich.Paper.ConditionalDecoder.OrderedSlabFormula

/-! # Data-independent orders for the equation, inequality and wire fields -/

noncomputable section

namespace Sandwich

open PolynomialSystems MvPolynomial

/-- The shared weak tests are followed by the one output equation. -/
def slabSharedOrder {ι : Type*} {f : ℕ} (free : ι ≃ Fin f) (d : ℕ) :
    TargetSlabWeakIndex ι d ⊕ Unit ≃ Fin (f * 2 + (f * 2 + d * 3) + 1) :=
  ((slabWeakOrder free d).sumCongr (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv

/-- The ordinal of a shared condition follows all the signed alternatives. -/
theorem slabSharedOrdinal {ι : Type*} {f d : ℕ} (free : ι ≃ Fin f)
    (p : TargetRationalProgram ι)
    (i : TargetSlabWeakIndex ι d ⊕ Unit) :
    (slabAtomOrder free p (.inr i)).val =
      d * 2 * (p.size + (1 + d)) + (slabSharedOrder free d i).val := by
  rw [orderedSharedAtom_vals]
  rcases i with i | _
  · rfl
  · simp [slabSharedOrder, finSumFinEquiv, Equiv.ofUnique]

end Sandwich
