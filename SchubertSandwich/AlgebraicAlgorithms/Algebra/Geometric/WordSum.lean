import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.PowerBank
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.Sum

/-! # The modular numerator sum for a scaled geometric reciprocal -/

namespace RelativizedClasses

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The jth term of the cleared reciprocal series. -/
def geometricWordTerm {q : ℕ} (scale terms : ℕ) (x : Word q) (j : ℕ) : Word q :=
  if j < terms then x ^ j * 2 ^ (scale * (terms - 1 - j)) else 0

/-- Shift the selected powers by static wire addresses and supply zero outside the term range. -/
def geometricWordTermGate (q scale terms wire : ℕ) : AddressedGate :=
  let i := wire % (carryAdderSchedule q).width
  let j := wire / (carryAdderSchedule q).width
  let shift := scale * (terms - 1 - j)
  if i < 2 ^ q ∧ j < terms ∧ shift ≤ i then
    .copy (j * (powerSchedule q 0 q).width + (i - shift))
  else .constant false

/-- The packed power words are shifted and summed by one balanced reduction. -/
abbrev geometricWordSumSchedule (q scale terms : ℕ) : LayerSchedule :=
  (powerBank q).routeInto (wordSumSchedule q) (geometricWordTermGate q scale terms)

private theorem geometricWordTermGate_eval {q : ℕ} (scale terms : ℕ) (x : Word q)
    (k : Fin (wordSumSchedule q).literalCount) :
    (geometricWordTermGate q scale terms k.val).eval ((powerBank q).contents (modularBit x)
      (powerBank q).depth) = wordSumInputs (geometricWordTerm scale terms x) k := by
  let n := 2 ^ q
  let A := carryAdderSchedule q
  let i := k.val % A.width
  have hA : 0 < A.width := by
    have h := A.literalCount_le
    change 2 * n ≤ A.width at h
    have hp : 0 < n := Nat.two_pow_pos _
    omega
  let j : Fin n := ⟨k.val / A.width, (Nat.div_lt_iff_lt_mul hA).mpr k.isLt⟩
  let sh := scale * (terms - 1 - j.val)
  let read := (powerBank q).contents (modularBit x) (powerBank q).depth
  change (if i < n ∧ j.val < terms ∧ sh ≤ i then
    .copy (j.val * (powerSchedule q 0 q).width + (i - sh)) else .constant false :
    AddressedGate).eval read =
    if hi : i < 2 * n then
      carryInputs (modularBit (geometricWordTerm scale terms x j.val)) (fun _ => false) ⟨i, hi⟩
    else false
  by_cases hin : i < n
  · have hi₂ : i < 2 * n := by omega
    rw [dite_eq_left hi₂, carryInputs, dite_eq_left (show i < 2 ^ q from hin)]
    by_cases hj : j.val < terms
    · rw [geometricWordTerm, ite_eq_left hj, modularBit_shift]
      change _ = (decide (sh ≤ i) && (x ^ j.val).val.testBit (i - sh))
      by_cases hsh : sh ≤ i
      · have hk : i - sh < n := (Nat.sub_le _ _).trans_lt hin
        rw [ite_eq_left ⟨hin, hj, hsh⟩, AddressedGate.eval]
        rw [show read (j.val * (powerSchedule q 0 q).width + (i - sh)) =
          modularBit (x ^ j.val) (⟨i - sh, hk⟩ : Fin n) from powerBank_contents x j ⟨i - sh, hk⟩]
        simp only [modularBit, hsh, decide_true, Bool.true_and]
      · simp only [hsh, and_false, ite_false, AddressedGate.eval, decide_false, Bool.false_and]
    · simp [geometricWordTerm, hj, AddressedGate.eval, modularBit]
  · have hskip : ¬(i < n ∧ j.val < terms ∧ sh ≤ i) := fun h => hin h.1
    rw [ite_eq_right hskip, AddressedGate.eval]
    by_cases hi : i < 2 * n
    · rw [dite_eq_left hi, carryInputs, dite_eq_right (show ¬ i < 2 ^ q from hin)]
    · rw [dite_eq_right hi]

/-- The word circuit returns precisely the finite reciprocal sum in the word ring. -/
theorem geometricWordSumSchedule_eval {q scale terms : ℕ} (hterms : terms ≤ 2 ^ q)
    (x : Word q) (i : Fin (2 ^ q)) :
    (geometricWordSumSchedule q scale terms).circuit.eval (modularBit x) i =
      modularBit (∑ j ∈ Finset.range terms, x ^ j * 2 ^ (scale * (terms - 1 - j))) i := by
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  have he : (fun k : Fin (wordSumSchedule q).literalCount =>
    (geometricWordTermGate q scale terms k.val).eval
      ((powerBank q).contents (modularBit x) (powerBank q).depth)) =
      wordSumInputs (geometricWordTerm scale terms x) := funext (geometricWordTermGate_eval
        scale terms x)
  rw [he, ← LayerSchedule.eval_eq_contents, wordSumSchedule_eval]
  congr 1
  calc
    _ = ∑ j ∈ Finset.range terms, geometricWordTerm scale terms x j := by
      symm
      apply Finset.sum_subset (Finset.range_mono hterms)
      intro j _ hj
      exact ite_eq_right (fun h => hj (Finset.mem_range.mpr h))
    _ = _ := Finset.sum_congr rfl fun j hj => ite_eq_left (Finset.mem_range.mp hj)

end RelativizedClasses
