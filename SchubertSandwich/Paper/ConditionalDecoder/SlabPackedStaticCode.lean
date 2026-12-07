import SchubertSandwich.Paper.ConditionalDecoder.SlabShortCoefficientSpec
import SchubertSandwich.Paper.ConditionalDecoder.GateCoefficientBits
import SchubertSandwich.Paper.ConditionalDecoder.SlabAtomAddress

/-! # One numerical dispatch for all static slab coefficients -/

noncomputable section

namespace Sandwich

open PolynomialSystems Complexity Encodings

/-- Fixed coefficients use only short gate descriptors, normal bins and published gate addresses. -/
def slabPackedStaticCode (free gates d L b s pivot slot : ℕ) (gateAt : ℕ → List Bool)
    (out : ℕ → ℕ) (derivative : ℕ → ℕ → ℕ) (negative : ℕ → Bool) (bin : ℕ → ℕ) :
    SlabAtomAddress → Option (List Bool)
  | .gate i => some (slabGateCoefficientWord free d (free + (d + d) + gates) i slot (gateAt i))
  | .maximum i sign => some (slabMaximumWord slot (3 ^ (free + i)) (b * slabShiftBudget d L) sign)
  | .offPivot i => if i = pivot then some (smallShiftWord 0 0) else
      if slot = 0 then none else some (slabOffPivotWord slot (3 ^ (free + (d + d) + out i))
        (3 ^ (free + (d + i))) (b * slabShiftBudget d L)
        (b * (slabShiftBudget d L - (i + 1) * s)))
  | .box j upper => some (slabBoxWord slot (3 ^ j) (b * slabShiftBudget d L) upper (negative j))
  | .derivative j upper => some (slabRowCoefficientWord slot d
      (slabRowMultiplicity d slot (fun i => 3 ^ (free + i))
        (fun i => 3 ^ (free + (d + d) + derivative i j)))
      (b * (slabShiftBudget d L - targetRadiusExponent d L)) (b * slabShiftBudget d L) upper)
  | .bin i test =>
      let w := 3 ^ (if test = 2 then free + (d + i) else free + i)
      let exp := if test = 0 then 2 * (bin i + 1) else if test = 1 then 2 * bin i else 0
      some (slabBinWord slot (w + w) (b * (slabShiftBudget d L - exp)) (b * slabShiftBudget d L)
        (decide (test = 0)) (decide (¬bin i < targetRadiusExponent d L)))
  | .endpoint => some (slabEndpointWord slot (3 ^ (free + (d + d) + out pivot))
      (3 ^ (free + (d + pivot))) (3 ^ (free + (d + d) + gates)) (b * slabShiftBudget d L)
      (b * (slabShiftBudget d L - targetRadiusExponent d L)))

variable {ι : Type*} [Fintype ι] {f d L : ℕ} (p : TargetRationalProgram ι)

local notation "W" => TargetSlabWires (d := d) p
local notation "K" => Fintype.card W

omit [Fintype ι] in
private theorem ternaryCoordinate (free : ι ≃ Fin f) (j : ι) :
    taggedTernaryPower (d := d) p free (.inl (.inl j)) = 3 ^ (free j).val := rfl

omit [Fintype ι] in
private theorem ternaryNormal (free : ι ≃ Fin f) (j : Fin d) :
    taggedTernaryPower p free (.inl (.inr (.inl j))) = 3 ^ (f + j.val) := rfl

omit [Fintype ι] in
private theorem ternarySlack (free : ι ≃ Fin f) (j : Fin d) :
    taggedTernaryPower p free (.inl (.inr (.inr j))) = 3 ^ (f + (d + j.val)) := rfl

omit [Fintype ι] in
private theorem ternaryGate (free : ι ≃ Fin f) (j : Fin p.size) :
    taggedTernaryPower (d := d) p free (.inr j) = 3 ^ (f + (d + d) + j.val) := rfl

/-- Numbering the requests gives precisely the shifted symbolic coefficient, or the prefix case. -/
theorem slabPackedStaticCode_spec (free : ι ≃ Fin f) (lits : RationalProgramLiterals p)
    (lo : ι → ℤ) (out : Fin d → Fin p.size) (Dout : Fin d → ι → Fin p.size)
    (negative : ℕ → Bool) (hn : ∀ j, lo j = if negative (free j).val then -1 else 0)
    (b s : ℕ) (m : Fin d → Fin (targetRadiusExponent d L + 1)) (pivot : Fin d)
    (gateWord : ℕ → List Bool) (outNumber : ℕ → ℕ) (derivative : ℕ → ℕ → ℕ) (bins : ℕ → ℕ)
    (hgate : ∀ i : Fin p.size, gateWord i.val =
      chartArithmeticGateWord (fun j => (free j).val) (lits.literal i) (p.gate i))
    (houtput : ∀ i : Fin d, outNumber i.val = (out i).val)
    (hderiv : ∀ (i : Fin d) (j : ι), derivative i.val (free j).val = (Dout i j).val)
    (hbin : ∀ i : Fin d, bins i.val = (m i).val)
    (r : TargetSlabAtomLabel p d) {slot : ℕ} (hslot : slot < 3 ^ (K + 1)) :
    slabPackedStaticCode f p.size d L b s pivot.val slot gateWord outNumber derivative negative bins
      (slabAtomAddress f p.size d (slabAtomOrder free p r).val) =
    (shiftedSlabStaticCoefficient p lits.literal lo out Dout b s m pivot r
      (slabOrderedMonomial p free slot)).map ShiftedCoefficient.code := by
  rw [slabAtomAddress_spec]
  rcases r with ⟨⟨i, e⟩, g | (_ | j)⟩ | ((⟨j, upper⟩ | (⟨j, upper⟩ | ⟨j, t⟩)) | _)
  · simp only [slabAtomAddressOfLabel, slabPackedStaticCode, shiftedSlabStaticCoefficient,
      Option.map_some, Option.some.injEq, hgate]
    exact slabGateCoefficientWord_spec (d := d) p free lits g hslot
  · simp only [slabAtomAddressOfLabel, slabPackedStaticCode, shiftedSlabStaticCoefficient,
      Option.map_some, Option.some.injEq]
    rw [← ternaryNormal p free i]
    exact slabMaximumWord_spec (L := L) p free b i e hslot
  · by_cases hj : j = pivot
    · subst j
      simp [slabAtomAddressOfLabel, slabPackedStaticCode, shiftedSlabStaticCoefficient,
        smallShiftWord]
    · have hne : j.val ≠ pivot.val := fun h => hj (Fin.ext h)
      simp only [slabAtomAddressOfLabel, slabPackedStaticCode, shiftedSlabStaticCoefficient,
        hne, hj, ite_false, slabOrderedMonomial_eq_zero (d := d) p free hslot]
      split
      · rfl
      · simp only [houtput, Option.map_some, Option.some.injEq]
        rw [← ternarySlack p free j, ← ternaryGate (d := d) p free (out j)]
        exact slabOffPivotWord_spec (L := L) p free out b s j hslot
  · simp only [slabAtomAddressOfLabel, slabPackedStaticCode, shiftedSlabStaticCoefficient,
      Option.map_some, Option.some.injEq]
    rw [← ternaryCoordinate (d := d) p free j]
    exact slabBoxWord_spec p free lo Dout b m j upper (negative (free j).val) (hn j) hslot
  · simp only [slabAtomAddressOfLabel, slabPackedStaticCode, shiftedSlabStaticCoefficient,
      Option.map_some, Option.some.injEq]
    apply slabRowCoefficientWord_spec p free lo Dout b m j upper hslot
    · intro i
      exact (ternaryNormal p free i).symm
    · intro i
      rw [hderiv, ternaryGate (d := d)]
  · simp only [slabAtomAddressOfLabel, slabPackedStaticCode, shiftedSlabStaticCoefficient,
      Option.map_some, Option.some.injEq, hbin]
    have wire (test : Fin 3) :
        3 ^ (if test.val = 2 then f + (d + j.val) else f + j.val) =
          taggedTernaryPower p free (if test.val = 2 then .inl (.inr (.inr j)) else .inl (.inr
            (.inl j))) := by
      split <;> simp [ternarySlack, ternaryNormal]
    rw [wire t]
    exact slabBinWord_spec p free lo Dout b m j t hslot
  · have hcard : K = f + (d + d) + p.size := by
      simpa only [Fintype.card_fin] using Fintype.card_congr (slabWireOrder (d := d) free p)
    simp only [slabAtomAddressOfLabel, slabPackedStaticCode, shiftedSlabStaticCoefficient,
      Option.map_some, Option.some.injEq, houtput]
    rw [← ternaryGate (d := d) p free (out pivot), ← ternarySlack p free pivot, ← hcard]
    exact slabEndpointWord_spec (L := L) p free out b pivot hslot

end Sandwich
