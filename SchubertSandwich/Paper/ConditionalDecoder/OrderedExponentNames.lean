import SchubertSandwich.Paper.ConditionalDecoder.SlabLabelOrders
import SchubertSandwich.PolynomialSystems.DecoderEncoding.ExistentialSigns
import Mathlib.Algebra.MvPolynomial.Rename

/-! # Reindexing chart variables while retaining the free elimination coordinate -/

noncomputable section

namespace PolynomialSystems

open MvPolynomial

/-- The quantified-variable permutation extends by fixing the distinguished last coordinate. -/
def extendQuantifiedPermutation {k : ℕ} (e : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) :=
  finSuccEquivLast.trans ((Equiv.optionCongr e).trans finSuccEquivLast.symm)

/-- Extending the permutation fixes the distinguished free-variable index. -/
@[simp] theorem extendQuantifiedPermutation_last {k : ℕ} (e : Equiv.Perm (Fin k)) :
    extendQuantifiedPermutation e (Fin.last k) = Fin.last k := by
  simp [extendQuantifiedPermutation]

/-- The extended permutation acts as the given permutation on quantified indices. -/
@[simp] theorem extendQuantifiedPermutation_castSucc {k : ℕ} (e : Equiv.Perm (Fin k))
    (i : Fin k) :
    extendQuantifiedPermutation e i.castSucc = (e i).castSucc := by
  simp [extendQuantifiedPermutation]

private theorem snoc_extendPermutation {k : ℕ} (e : Equiv.Perm (Fin k)) (x : Fin k → ℝ)
    (y : ℝ) : Fin.snoc x y ∘ extendQuantifiedPermutation e = Fin.snoc (x ∘ e) y := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp
  · simp

end PolynomialSystems

namespace Sandwich

open PolynomialSystems

/-- Transport the explicit chart order to the cardinality index of the algebraic formula. -/
def canonicalSlabWireOrder {ι : Type*} [Fintype ι] {f d : ℕ}
    (free : ι ≃ Fin f) (p : TargetRationalProgram ι) :
    TargetSlabWires (d := d) p ≃ Fin (Fintype.card (TargetSlabWires (d := d) p)) :=
  let e := slabWireOrder (d := d) free p
  e.trans (finCongr (by simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm))

/-- Changing from abstract labels to chart indices preserves the named variable at every wire. -/
theorem canonicalSlabWire_renaming {ι : Type*} [Fintype ι] {f d : ℕ} (free : ι ≃ Fin f)
    (p : TargetRationalProgram ι) (w : TargetSlabWires (d := d) p) :
    extendQuantifiedPermutation ((Fintype.equivFin (TargetSlabWires (d := d) p)).symm.trans
      (canonicalSlabWireOrder free p)) (targetSlabAtomWire p w) =
      (canonicalSlabWireOrder free p w).castSucc := by
  rw [targetSlabAtomWire, extendQuantifiedPermutation_castSucc]
  simp

end Sandwich
