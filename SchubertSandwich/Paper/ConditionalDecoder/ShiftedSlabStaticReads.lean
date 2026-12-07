import SchubertSandwich.Paper.ConditionalDecoder.ShiftedSlabEquationReads
import SchubertSandwich.Paper.ConditionalDecoder.ShiftedSlabWeakReads

/-! # The static coefficient table of a shifted chart slab -/

noncomputable section

namespace Sandwich

open MvPolynomial PolynomialSystems

variable {ι : Type*} [Fintype ι] {d L : ℕ} (p : TargetRationalProgram ι)

local notation "k" => Fintype.card (TargetSlabWires (d := d) p)

private theorem targetSlabAtomWire_inj :
    Function.Injective (targetSlabAtomWire (d := d) p) := by
  intro x y h
  apply (Fintype.equivFin (TargetSlabWires (d := d) p)).injective
  apply Fin.ext
  exact congrArg (fun j : Fin (k + 1) => j.val) h

private theorem last_not_mem_targetSlabAtomWire :
    Fin.last k ∉ Set.range (targetSlabAtomWire (d := d) p) := by
  rintro ⟨x, hx⟩
  have h := congrArg Fin.val hx
  change ((Fintype.equivFin (TargetSlabWires (d := d) p)) x).val = k at h
  exact (Nat.ne_of_lt ((Fintype.equivFin (TargetSlabWires (d := d) p)) x).isLt) h

/-- Only the constant term of an off-pivot center needs a prefix lookup. -/
def shiftedSlabStaticCoefficient (literals : Fin p.size → ℚ) (lo : ι → ℤ)
    (out : Fin d → Fin p.size) (Dout : Fin d → ι → Fin p.size) (b s : ℕ)
    (m : Fin d → Fin (targetRadiusExponent d L + 1)) (pivot : Fin d)
    (r : TargetSlabAtomLabel p d) (e : Fin (k + 1) →₀ ℕ) : Option ShiftedCoefficient :=
  let wire := targetSlabAtomWire (d := d) p
  match r with
  | .inl (_, .inl i) => some ⟨integralGateCoefficient p wire literals Sum.inl i e, 0⟩
  | .inl ((maxIndex, negative), .inr (.inl _)) =>
      some (slabMaximumCoefficient (L := L) p wire b maxIndex negative e)
  | .inl (_, .inr (.inr i)) => if i = pivot then some ⟨0, 0⟩
      else if e = 0 then none else some (slabOffPivotVariableCoefficient (L := L) p wire
        out b s i e)
  | .inr (.inl i) => some (shiftedSlabWeakCoefficient p wire lo Dout b m i e)
  | .inr (.inr _) => some (slabOutputCoefficient p wire (Fin.last k) out b L pivot e)

end Sandwich
