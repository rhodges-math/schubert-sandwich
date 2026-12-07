import SchubertSandwich.Paper.SignedCoefficientTraceWire

/-! # Correspondence between a checkpoint row and a signed monomial transition -/

namespace Sandwich

open Schubert.FinPermutation SchubertPolynomial

/-- The finite exponent vector and sign stored at a row of one phase. -/
def dividedPhaseState (n : ℕ) (bits : List Bool) (row : ℕ) : DividedPathState n :=
  (decide (dividedPhaseCell n bits row 1 = 1),
    fun i => dividedPhaseCell n bits row (i.val + 2))

/-- A Boolean sign field is recovered exactly from its decoded sign. -/
theorem dividedPhaseState_sign (n : ℕ) (bits : List Bool) (j : ℕ)
    (h : dividedPhaseCell n bits j 1 ≤ 1) :
    (dividedPhaseState n bits j).1.toNat = dividedPhaseCell n bits j 1 := by
  have hb : dividedPhaseCell n bits j 1 = 0 ∨ dividedPhaseCell n bits j 1 = 1 := by omega
  rcases hb with hb | hb <;> simp [dividedPhaseState, hb]

/-- Numeric sign fields agree exactly when their Boolean signs agree. -/
theorem dividedSign_value_eq (a b : Bool) : a.toNat = b.toNat ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem branchExponents_entry {n : ℕ} (letter : AdjacentPosition n)
    (a : Fin n → ℕ) (k : ℕ) (i : Fin n) :
    monomialBranchExponents letter.left letter.right a k i =
      if i.val = letter.right.val then
        (if a letter.right < a letter.left then a letter.right + k else a letter.right - 1 - k)
      else if i.val = letter.left.val then
        (if a letter.right < a letter.left then a letter.left - 1 - k else a letter.left + k)
      else a i := by
  by_cases hr : i = letter.right
  · subst i
    simp only [monomialBranchExponents, ite_true]
    split <;> simp only [Function.update_self]
  by_cases hl : i = letter.left
  · subst i
    have hrv : letter.left.val ≠ letter.right.val := fun he => hr (Fin.ext he)
    simp only [monomialBranchExponents, hrv, ite_false, ite_true]
    split <;> simp only [Function.update_of_ne hr, Function.update_self]
  have hlv : i.val ≠ letter.left.val := fun he => hl (Fin.ext he)
  have hrv : i.val ≠ letter.right.val := fun he => hr (Fin.ext he)
  simp only [monomialBranchExponents, hrv, hlv, ite_false]
  split <;> simp only [Function.update_of_ne hr, Function.update_of_ne hl]

/-- On a proper sign field, the raw row check is exactly the typed transition law. -/
theorem dividedPhaseStep_iff {n : ℕ} (letter : AdjacentPosition n) (j : ℕ)
    (bits : List Bool) (hs : dividedPhaseCell n bits (j + 1) 1 ≤ 1) :
    DividedPhaseStepCheck n letter.left.val j bits ↔
      dividedPathStep letter (dividedPhaseCell n bits j 0) (dividedPhaseState n bits j) =
        some (dividedPhaseState n bits (j + 1)) := by
  let a := (dividedPhaseState n bits j).2
  let current := (dividedPhaseState n bits j).1
  let next := dividedPhaseState n bits (j + 1)
  let choice := dividedPhaseCell n bits j 0
  have hsr : next.1.toNat = dividedPhaseCell n bits (j + 1) 1 :=
    dividedPhaseState_sign n bits (j + 1) hs
  have hfields :
      DividedPhaseStepCheck n letter.left.val j bits ↔
        choice < monomialBranchCount letter.left letter.right a ∧
          next.1.toNat = (current ^^ monomialBranchNegative letter.left letter.right a).toNat ∧
          ∀ i : Fin n, next.2 i = monomialBranchExponents letter.left letter.right a choice i := by
    unfold DividedPhaseStepCheck
    rw [hsr]
    change (_ ∧ _ ∧ ∀ i < n, _) ↔ (_ ∧ _ ∧ ∀ i : Fin n, _)
    apply and_congr Iff.rfl
    apply and_congr Iff.rfl
    constructor
    · intro h i
      rw [branchExponents_entry]
      exact h i.val i.isLt
    · intro h i hi
      have hh := h ⟨i, hi⟩
      rw [branchExponents_entry] at hh
      exact hh
  rw [hfields, dividedPathStep]
  by_cases h : choice < monomialBranchCount letter.left letter.right a
  · rw [ite_eq_left h]
    constructor
    · rintro ⟨_, hsgn, hx⟩
      apply congrArg some
      refine Prod.ext ?_ (funext fun i => (hx i).symm)
      exact (dividedSign_value_eq _ _).mp hsgn.symm
    · intro he
      have he' := Option.some.inj he
      exact ⟨h, congrArg (fun a : DividedPathState n => a.1.toNat) he'.symm,
        fun i => congrArg (fun a : DividedPathState n => a.2 i) he'.symm⟩
  · rw [ite_eq_right h]
    simp only [h, false_and, reduceCtorEq]

end Sandwich
