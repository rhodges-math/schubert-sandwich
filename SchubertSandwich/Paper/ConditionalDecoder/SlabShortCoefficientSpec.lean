import SchubertSandwich.Paper.ConditionalDecoder.SlabShortCoefficientWords
import SchubertSandwich.Paper.ConditionalDecoder.SlabDerivativeCoefficientSpec

/-! # Validate sparse coefficient words against the computed shifted slab -/

noncomputable section

namespace Sandwich

open PolynomialSystems MvPolynomial

variable {ι : Type*} [Fintype ι] {d f L : ℕ} (p : TargetRationalProgram ι)

local notation "W" => TargetSlabWires (d := d) p
local notation "K" => Fintype.card W

private theorem slot_eq_linear_iff (free : ι ≃ Fin f) {slot : ℕ} (hs : slot < 3 ^ (K + 1))
    (w : W) :
    Finsupp.single (targetSlabAtomWire p w) 1 = slabOrderedMonomial p free slot ↔
      slot = taggedTernaryPower p free w := by
  rw [taggedTernaryPower_eq, eq_comm (a := Finsupp.single (targetSlabAtomWire p w) 1)]
  exact slabOrderedMonomial_eq_linear p free hs (targetSlabAtomWire p w)

private theorem slot_linearValue (free : ι ≃ Fin f) {slot : ℕ} (hs : slot < 3 ^ (K + 1)) (w : W) :
    linearWireCoefficient (slabOrderedMonomial p free slot) (targetSlabAtomWire p w) =
      if slot = taggedTernaryPower p free w then 1 else 0 := by
  simp only [linearWireCoefficient, slot_eq_linear_iff p free hs w]

private theorem slot_zero_right (free : ι ≃ Fin f) {slot : ℕ} (hs : slot < 3 ^ (K + 1)) :
    (0 : Fin (K + 1) →₀ ℕ) = slabOrderedMonomial p free slot ↔ slot = 0 := by
  rw [eq_comm (a := (0 : Fin (K + 1) →₀ ℕ)), slabOrderedMonomial_eq_zero (d := d) p free hs]

/-- The maximum equation's compact word encodes its exact signed mantissa. -/
theorem slabMaximumWord_spec (free : ι ≃ Fin f) (b : ℕ) (i : Fin d) (negative : Bool)
    {slot : ℕ} (hs : slot < 3 ^ (K + 1)) :
    slabMaximumWord slot (taggedTernaryPower p free (.inl (.inr (.inl i)))) (b * slabShiftBudget
      d L) negative =
      (slabMaximumCoefficient (L := L) p (targetSlabAtomWire p) b i negative
        (slabOrderedMonomial p free slot)).code := by
  let w : W := .inl (.inr (.inl i))
  let v := taggedTernaryPower p free w
  have hv : 0 < v := by unfold v taggedTernaryPower; positivity
  change slabMaximumWord slot v (b * slabShiftBudget d L) negative = _
  unfold slabMaximumCoefficient slabMaximumWord
  simp only [slot_linearValue p free hs (.inl (.inr (.inl i))), slot_zero_right (d := d) p free hs]
  change _ = smallShiftWord ((if slot = v then 1 else 0) -
    (if slot = 0 then if negative then -1 else 1 else 0)) _
  by_cases hz : slot = 0
  · have hv' : (0 : ℕ) ≠ v := by omega
    cases negative <;> simp [hz, hv']
  · by_cases hv' : slot = v <;> simp [hz, hv', Nat.ne_of_gt hv]

/-- Lower endpoints of the rational charts are encoded by their $-1$ flag. -/
theorem slabBoxWord_spec (free : ι ≃ Fin f) (lo : ι → ℤ) (out : Fin d → ι → Fin p.size)
    (b : ℕ) (m : Fin d → Fin (targetRadiusExponent d L + 1)) (j : ι)
    (upper lowerNegative : Bool) (hlo : lo j = if lowerNegative then -1 else 0)
    {slot : ℕ} (hs : slot < 3 ^ (K + 1)) :
    slabBoxWord slot (taggedTernaryPower (d := d) p free (.inl (.inl j))) (b * slabShiftBudget d L)
      upper lowerNegative =
      (shiftedSlabWeakCoefficient p (targetSlabAtomWire p) lo out b m (.inl (j, upper))
        (slabOrderedMonomial p free slot)).code := by
  let w : W := .inl (.inl j)
  let v := taggedTernaryPower p free w
  change slabBoxWord slot v (b * slabShiftBudget d L) upper lowerNegative = _
  unfold shiftedSlabWeakCoefficient
  simp only [slabOrderedMonomial_eq_zero (d := d) p free hs]
  by_cases hz : slot = 0
  · cases upper <;> cases lowerNegative <;>
      simp [slabBoxWord, shiftedSlabWeakForm, hz, smallShiftWord, hlo]
  · have hlinear := slot_linearValue p free hs w
    cases upper <;> cases lowerNegative <;>
      simp [slabBoxWord, shiftedSlabWeakForm, hz, smallShiftWord, coeff_X_wire, hlinear, v, w]
    all_goals split <;> simp

/-- The off-pivot word reads the part of the equation that is independent of the prefix. -/
theorem slabOffPivotWord_spec (free : ι ≃ Fin f) (out : Fin d → Fin p.size) (b s : ℕ) (i : Fin d)
    {slot : ℕ} (hs : slot < 3 ^ (K + 1)) :
    slabOffPivotWord slot (taggedTernaryPower (d := d) p free (.inr (out i)))
      (taggedTernaryPower p free (.inl (.inr (.inr i)))) (b * slabShiftBudget d L)
      (b * (slabShiftBudget d L - targetCoordinateNumber i * s)) =
      (slabOffPivotVariableCoefficient (L := L) p (targetSlabAtomWire p) out b s i
        (slabOrderedMonomial p free slot)).code := by
  unfold slabOffPivotVariableCoefficient shiftedVariableCoefficient slabOffPivotWord
  simp only [slot_eq_linear_iff p free hs (.inl (.inr (.inr i)))]
  simp only [coeff_X_wire, slot_linearValue p free hs (.inr (out i))]
  split
  · rfl
  · split <;> rfl

/-- The final free variable follows all bounded and gate variables. -/
theorem slabEndpointWord_spec (free : ι ≃ Fin f) (out : Fin d → Fin p.size) (b : ℕ) (pivot : Fin d)
    {slot : ℕ} (hs : slot < 3 ^ (K + 1)) :
    slabEndpointWord slot (taggedTernaryPower (d := d) p free (.inr (out pivot)))
      (taggedTernaryPower p free (.inl (.inr (.inr pivot)))) (3 ^ K) (b * slabShiftBudget d L)
      (b * (slabShiftBudget d L - targetRadiusExponent d L)) =
      (slabOutputCoefficient p (targetSlabAtomWire p) (Fin.last K) out b L pivot
        (slabOrderedMonomial p free slot)).code := by
  let outWire : W := .inr (out pivot)
  let slackWire : W := .inl (.inr (.inr pivot))
  let outPower := taggedTernaryPower p free outWire
  let slackPower := taggedTernaryPower p free slackWire
  have hend : (slabReindexWires (d := d) p free (Fin.last K)).val = K := by
    simp [slabReindexWires]
  have heq := linearWireCoefficient_address p free hs (Fin.last K)
  rw [hend] at heq
  have heo : outPower < 3 ^ K := by
    unfold outPower
    rw [taggedTernaryPower_eq]
    rw [slabReindexWires, canonicalSlabWire_renaming]
    exact pow_lt_pow_right₀ (by decide : 1 < 3) (canonicalSlabWireOrder free p outWire).isLt
  change slabEndpointWord slot outPower slackPower _ _ _ = _
  unfold slabEndpointWord slabOutputCoefficient shiftedVariableCoefficient
  simp only [slot_eq_linear_iff p free hs (.inl (.inr (.inr pivot)))]
  simp only [coeff_sub, coeff_X_wire, slot_linearValue p free hs (.inr (out pivot)), heq]
  let endpointPower : ℕ := 3 ^ K
  let full := b * slabShiftBudget d L
  let radius := b * (slabShiftBudget d L - targetRadiusExponent d L)
  change (if slot = slackPower then smallShiftWord 1 radius
    else if slot = outPower then smallShiftWord 1 full
    else if slot = endpointPower then smallShiftWord (-1) full else smallShiftWord 0 full) =
    ((if slot = slackPower then ⟨1, radius⟩ else
      ⟨(if slot = outPower then (1 : ℤ) else 0) - ((decide (slot = endpointPower)).toNat : ℤ),
        full⟩) : ShiftedCoefficient).code
  by_cases hslack : slot = slackPower
  · simp only [hslack, ite_true, smallShiftWord]
  by_cases ho : slot = outPower
  · subst slot
    have hne : outPower ≠ endpointPower := Nat.ne_of_lt heo
    simp [hslack, hne, smallShiftWord]
  by_cases hy : slot = endpointPower
  · subst slot
    simp [hslack, ho, smallShiftWord]
  · simp [hslack, ho, hy, smallShiftWord]

private theorem slot_squareValue (free : ι ≃ Fin f) {slot : ℕ} (hs : slot < 3 ^ (K + 1)) (w : W) :
    ((X (targetSlabAtomWire p w) : MvPolynomial (Fin (K + 1)) ℤ) ^ 2).coeff
      (slabOrderedMonomial p free slot) =
      if slot = taggedTernaryPower p free w + taggedTernaryPower p free w then 1 else 0 := by
  rw [pow_two, coeff_mulX_wire, quadraticWireCoefficient_address p free hs, ← taggedTernaryPower_eq]
  split <;> rename_i he <;> simp [he]

/-- The three bin tests use the normal or the slack, with the precise shift of the corresponding
endpoint of the bin. -/
theorem slabBinWord_spec (free : ι ≃ Fin f) (lo : ι → ℤ) (out : Fin d → ι → Fin p.size)
    (b : ℕ) (m : Fin d → Fin (targetRadiusExponent d L + 1)) (i : Fin d) (test : Fin 3)
    {slot : ℕ} (hs : slot < 3 ^ (K + 1)) :
    let wire : W := if test.val = 2 then .inl (.inr (.inr i)) else .inl (.inr (.inl i))
    let power := taggedTernaryPower p free wire
    let shift := b * (slabShiftBudget d L -
      if test.val = 0 then 2 * ((m i).val + 1) else if test.val = 1 then 2 * (m i).val else 0)
    slabBinWord slot (power + power) shift (b * slabShiftBudget d L)
      (decide (test.val = 0)) (decide (¬(m i).val < targetRadiusExponent d L)) =
      (shiftedSlabWeakCoefficient p (targetSlabAtomWire p) lo out b m (.inr (.inr (i, test)))
        (slabOrderedMonomial p free slot)).code := by
  let normWire : W := .inl (.inr (.inl i))
  let slackWire : W := .inl (.inr (.inr i))
  have hn := slot_squareValue p free hs normWire
  have hv := slot_squareValue p free hs slackWire
  unfold shiftedSlabWeakCoefficient
  simp only [slabOrderedMonomial_eq_zero (d := d) p free hs]
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun _ => ?_) k) test
  all_goals simp only [shiftedSlabWeakForm, Fin.cases_zero, Fin.cases_succ]
  · by_cases hz : slot = 0 <;> by_cases hb : (m i).val < targetRadiusExponent d L <;>
      simp [slabBinWord, hz, hb, smallShiftWord, hn, normWire]
    all_goals split <;> simp
  · by_cases hz : slot = 0 <;>
      simp [slabBinWord, hz, smallShiftWord, hn, normWire]
    split <;> simp
  · by_cases hz : slot = 0 <;>
      simp [slabBinWord, hz, smallShiftWord, hv, slackWire]
    split <;> simp

end Sandwich
