import SchubertSandwich.Paper.ConditionalDecoder.SlabDerivativeCoefficient
import SchubertSandwich.Paper.ConditionalDecoder.ShiftedCoefficientWord

/-! # The packed derivative-row reader agrees with the shifted coefficient -/

noncomputable section

namespace Sandwich

open PolynomialSystems MvPolynomial

variable {ι : Type*} [Fintype ι] {d f L : ℕ} (p : TargetRationalProgram ι)

local notation "K" => Fintype.card (TargetSlabWires (d := d) p)

/-- The ternary power associated to one labelled slab variable. -/
def taggedTernaryPower (free : ι ≃ Fin f) (w : TargetSlabWires (d := d) p) : ℕ :=
  3 ^ (slabWireOrder free p w).val

/-- The explicit numerical order computes the same monomial power as reindexing the abstract
wire. -/
theorem taggedTernaryPower_eq (free : ι ≃ Fin f) (w : TargetSlabWires (d := d) p) :
    taggedTernaryPower p free w = 3 ^ (slabReindexWires p free (targetSlabAtomWire p w)).val := by
  unfold slabReindexWires
  rw [canonicalSlabWire_renaming]
  rfl

private theorem slabRowMultiplicity_cast (d slot : ℕ) (normal derivative : ℕ → ℕ) :
    (slabRowMultiplicity d slot normal derivative : ℤ) =
      ∑ i : Fin d, ((decide (slot = normal i.val + derivative i.val)).toNat : ℤ) := by
  rw [slabRowMultiplicity, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
    Fin.sum_univ_eq_sum_range (fun i => ((decide (slot = normal i + derivative i)).toNat : ℤ))]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : slot = normal i + derivative i <;> simp [h]

/-- Short ternary wire powers determine the derivative row's exact coefficient. -/
theorem slabRowMultiplicity_spec (free : ι ≃ Fin f) (out : Fin d → ι → Fin p.size)
    (j : ι) {slot : ℕ} (hs : slot < 3 ^ (K + 1)) (normal derivative : ℕ → ℕ)
    (hn : ∀ i : Fin d, normal i.val = taggedTernaryPower p free (.inl (.inr (.inl i))))
    (hg : ∀ i : Fin d, derivative i.val = taggedTernaryPower (d := d) p free (.inr (out i j))) :
    (rename (targetSlabAtomWire p) (integralSlabRow p out j)).coeff (slabOrderedMonomial p
      free slot) =
      (slabRowMultiplicity d slot normal derivative : ℤ) := by
  rw [integralSlabRow_coefficient, slabRowMultiplicity_cast]
  apply Finset.sum_congr rfl
  intro i _
  rw [hn i, hg i, taggedTernaryPower_eq, taggedTernaryPower_eq, quadraticWireCoefficient_address
    p free hs]

/-- The derivative inequality stores the scaled radius, or the signed derivative-row coefficient. -/
theorem slabRowCoefficientWord_spec (free : ι ≃ Fin f) (lo : ι → ℤ) (out : Fin d → ι → Fin p.size)
    (b : ℕ) (m : Fin d → Fin (targetRadiusExponent d L + 1)) (j : ι) (upper : Bool)
    {slot : ℕ} (hs : slot < 3 ^ (K + 1)) (normal derivative : ℕ → ℕ)
    (hn : ∀ i : Fin d, normal i.val = taggedTernaryPower p free (.inl (.inr (.inl i))))
    (hg : ∀ i : Fin d, derivative i.val = taggedTernaryPower (d := d) p free (.inr (out i j))) :
    slabRowCoefficientWord slot d (slabRowMultiplicity d slot normal derivative)
      (b * (slabShiftBudget d L - targetRadiusExponent d L)) (b * slabShiftBudget d L) upper =
      (shiftedSlabWeakCoefficient p (targetSlabAtomWire p) lo out b m (.inr (.inl (j, upper)))
        (slabOrderedMonomial p free slot)).code := by
  unfold slabRowCoefficientWord shiftedSlabWeakCoefficient
  simp only [slabOrderedMonomial_eq_zero (d := d) p free hs]
  by_cases hz : slot = 0
  · simp [hz, shiftedSlabWeakForm, ShiftedCoefficient.code]
  have hm := slabRowMultiplicity_spec p free out j hs normal derivative hn hg
  cases upper <;>
    simp [hz, shiftedSlabWeakForm, ShiftedCoefficient.code, hm,
      show slabRowMultiplicity d slot normal derivative ≠ 0 ↔
        0 < slabRowMultiplicity d slot normal derivative from by omega]

end Sandwich
