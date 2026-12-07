import SchubertSandwich.Paper.ConditionalDecoder.SlabCoefficientPlan
import SchubertSandwich.Paper.ConditionalDecoder.OrderedSlabFormula
import SchubertSandwich.PolynomialSystems.DecoderEncoding.QELiteralAddressRead

/-! # Every ordered elimination input bit has an earlier-record read plan -/

noncomputable section

namespace Sandwich

open PolynomialSystems MvPolynomial

variable {ι : Type*} [Fintype ι] {d L : ℕ} (p : TargetRationalProgram ι)

local notation "K" => Fintype.card (TargetSlabWires (d := d) p)
local notation "A" => TargetSlabAtomLabel p d
local notation "E" => (Fin p.size ⊕ (Unit ⊕ Fin d))
local notation "I" => (TargetSlabWeakIndex ι d ⊕ Unit)
local notation "B" => (Fin d × Bool)

/-- Recover the source exponent vector of an ordered dense coefficient slot. -/
def slabOrderedMonomial {free : ℕ} (wire : ι ≃ Fin free) (slot : ℕ) : Fin (K + 1) →₀ ℕ :=
  (Finsupp.equivCongrLeft (slabReindexWires (d := d) p wire)).symm
    ((PolynomialSystems.denseMonomial) (K + 1) 3 slot)

private theorem orderedSlab_denseCoefficient {free atoms equations shared choices : ℕ}
    (wire : ι ≃ Fin free) (a : A ≃ Fin atoms) (e : E ≃ Fin equations)
    (i : I ≃ Fin shared) (b : B ≃ Fin choices)
    (q : A → MvPolynomial (Fin (K + 1)) ℤ) (j : Fin atoms) (slot : ℕ) :
    (targetSlabOrderedFormula p wire a e i b q).denseCoefficient 2 j slot =
      (q (a.symm j)).coeff (slabOrderedMonomial (d := d) p wire slot) := by
  let perm := slabReindexWires (d := d) p wire
  let m := (PolynomialSystems.denseMonomial) (K + 1) 3 slot
  let pre := slabOrderedMonomial (d := d) p wire slot
  have hpre : Finsupp.mapDomain perm pre = m := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.equivCongrLeft_apply]
    exact (Finsupp.equivCongrLeft perm).apply_symm_apply m
  have h := coeff_rename_mapDomain perm perm.injective (q (a.symm j)) pre
  rw [hpre] at h
  exact h

end Sandwich

