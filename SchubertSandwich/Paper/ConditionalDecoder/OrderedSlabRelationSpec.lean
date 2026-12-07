import SchubertSandwich.Paper.ConditionalDecoder.SlabSyntaxLiterals
import SchubertSandwich.Paper.ConditionalDecoder.SlabCanonicalFormula

/-! # Exact relation tags for every signed or shared ordered atom -/

noncomputable section

namespace Sandwich

open PolynomialSystems MvPolynomial

private theorem orderedSlabWeakRange {ι : Type*} {f d : ℕ} (free : ι ≃ Fin f)
    (p : TargetRationalProgram ι) (r : TargetSlabAtomLabel p d) :
    let alternatives := d * 2 * (p.size + (1 + d))
    let weak := f * 2 + (f * 2 + d * 3)
    let i := (slabAtomOrder free p r).val
    (if alternatives ≤ i ∧ i < alternatives + weak then SignTest.ge else SignTest.eq) =
      targetSlabAtomSign p r := by
  dsimp only
  rcases r with ⟨b, e⟩ | (j | u)
  · rw [orderedSignedAtom_vals]
    let eqs := p.size + (1 + d)
    have hr : (slabNormalOrder d b).val * eqs + (slabEquationOrder p.size d e).val < d * 2
      * eqs := by
      calc
        _ < ((slabNormalOrder d b).val + 1) * eqs := by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.add_lt_add_left (slabEquationOrder p.size d e).isLt _
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (slabNormalOrder d b).isLt)
    dsimp only [eqs] at hr
    simp [targetSlabAtomSign, Nat.not_le.mpr hr]
  · rw [orderedSharedAtom_vals]
    have h := (slabWeakOrder free d j).isLt
    have hle : d * 2 * (p.size + (1 + d)) ≤ d * 2 * (p.size + (1 + d)) +
        (slabWeakOrder free d j).val := Nat.le_add_right _ _
    have hlt := Nat.add_lt_add_left h (d * 2 * (p.size + (1 + d)))
    simp [targetSlabAtomSign, hle, hlt]
  · rw [orderedSharedAtom_vals]
    simp [targetSlabAtomSign]

end Sandwich
