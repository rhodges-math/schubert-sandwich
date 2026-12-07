import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.MomentProjectionSchedule

/-! # Exact modular product sums for the moment projection -/

namespace RelativizedClasses

open PolynomialSystems
open scoped Polynomial BigOperators

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The exact modular factor read by one projection address. -/
noncomputable def momentProjectionFactor {q : ℕ} (n base outer inner lift : ℕ)
    (a : Word q) (p : (Word q)[X]) (output term factor : ℕ) : Word q :=
  let addr := projectedResultantCoefficientAddress n base outer inner lift output term
  let exponent := momentProjectionExponent n base term
  if factor = 0 then
    if term < base ^ (n + 1) ∧ term % base = output % base ∧ addr < 2 ^ q then p.coeff addr else 0
  else if factor = 1 then
    if exponent < 2 ^ q then a ^ exponent else 0
  else 1

private theorem momentProjectionFactorGate_eval {q : ℕ} (n base outer inner lift : ℕ)
    (a : Word q) (p : (Word q)[X]) (row term factor bit : Fin (2 ^ q)) :
    (momentProjectionFactorGate q n base outer inner lift row.val term.val factor.val bit.val).eval
      ((polynomialEvalFrame q).contents (polynomialEvalInputs a p) (polynomialEvalFrame q).depth) =
      modularBit (momentProjectionFactor n base outer inner lift a p row.val term.val
        factor.val) bit := by
  dsimp only [momentProjectionFactorGate, momentProjectionFactor]
  by_cases h₀ : factor.val = 0
  · rw [ite_eq_left h₀, ite_eq_left h₀]
    let addr := projectedResultantCoefficientAddress n base outer inner lift row.val term.val
    by_cases h : term.val < base ^ (n + 1) ∧ term.val % base = row.val % base ∧ addr < 2 ^ q
    · rw [ite_eq_left h, ite_eq_left h, AddressedGate.eval]
      exact polynomialEvalFrame_coeff a p ⟨addr, h.2.2⟩ bit
    · rw [ite_eq_right h, ite_eq_right h, AddressedGate.eval]
      simp only [modularBit, ZMod.val_zero, Nat.zero_testBit]
  · rw [ite_eq_right h₀, ite_eq_right h₀]
    by_cases h₁ : factor.val = 1
    · rw [ite_eq_left h₁, ite_eq_left h₁]
      let e := momentProjectionExponent n base term.val
      by_cases he : e < 2 ^ q
      · rw [ite_eq_left he, ite_eq_left he, AddressedGate.eval]
        exact polynomialEvalFrame_power a p ⟨e, he⟩ bit
      · rw [ite_eq_right he, ite_eq_right he, AddressedGate.eval]
        simp only [modularBit, ZMod.val_zero, Nat.zero_testBit]
    · rw [ite_eq_right h₁, ite_eq_right h₁, AddressedGate.eval, modularBit_one]

private theorem momentProjectionFactor_prod {q : ℕ} (hq : 0 < q) (n base outer inner lift : ℕ)
    (a : Word q) (p : (Word q)[X]) (o t : ℕ) :
    let f := momentProjectionFactor n base outer inner lift a p o t
    (∏ j ∈ Finset.range (2 ^ q), f j) = f 0 * f 1 := by
  intro f
  have h := Finset.prod_subset (f := f)
    (Finset.range_subset_range.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) hq))
    (fun i _ hi => by
      have h₂ : 2 ≤ i := Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))
      simp only [f, momentProjectionFactor, ite_eq_right (by omega : i ≠ 0),
        ite_eq_right (by omega : i ≠ 1)])
  rw [← h]
  change (∏ j ∈ Finset.range (1 + 1), f j) = f 0 * f 1
  rw [Finset.prod_range_succ, Finset.prod_range_one]

/-- The modular output bank sums the retained coefficients times their
moment powers, with a zero contribution from every padding slot. -/
theorem momentProjectionSchedule_modular {q : ℕ} (hq : 0 < q)
    (n base outer inner lift : ℕ) (a : Word q) (p : (Word q)[X]) (row bit : Fin (2 ^ q)) :
    let C := momentProjectionSchedule q n base outer inner lift
    let f := momentProjectionFactor n base outer inner lift a p row.val
    C.contents (polynomialEvalInputs a p) C.depth (row.val * (wordSumSchedule q).width + bit.val) =
      modularBit (∑ t : Fin (2 ^ q), f t.val 0 * f t.val 1) bit := by
  intro C f
  change (wordProductSums (polynomialEvalFrame q) q
    (wordProductFactorRoute q (momentProjectionFactorGate q n base outer inner lift))).contents
    (polynomialEvalInputs a p) _ _ = _
  rw [wordProductSums_routedContents (source := polynomialEvalFrame q) (polynomialEvalInputs a p)
    (momentProjectionFactor n base outer inner lift a p)
    (momentProjectionFactorGate_eval n base outer inner lift a p) row bit]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  exact momentProjectionFactor_prod hq n base outer inner lift a p row.val t.val

end RelativizedClasses
