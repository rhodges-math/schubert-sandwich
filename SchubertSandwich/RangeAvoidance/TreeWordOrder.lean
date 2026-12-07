import SchubertSandwich.RangeAvoidance.Iteration
import Mathlib.Data.List.GetD

/-! # A bounded first-difference test for bit-word order

The canonical word order is inherited from list lexicographic order. Equal
length excludes proper-prefix comparisons, leaving one bounded position whose
preceding bits agree and whose two bits are false and true respectively.
-/

namespace RangeAvoidance

/-- Lexicographic order on exact-width bit words is witnessed by the first differing position. -/
theorem word_lt_iff_first_difference {m : ℕ} (a b : List.Vector Bool m) :
    a < b ↔ ∃ i, i < m ∧ a.val.take i = b.val.take i ∧
      a.val.getD i false = false ∧ b.val.getD i false = true := by
  change a.val < b.val ↔ _
  constructor
  · intro hab
    rcases List.lt_iff_exists.mp hab with hshort | ⟨i, hai, hbi, hbefore, hbit⟩
    · have ha := a.property
      have hb := b.property
      omega
    · have hi : i < m := by simpa only [a.property] using hai
      obtain ⟨hfalse, htrue⟩ := Bool.lt_iff.mp hbit
      refine ⟨i, hi, ?_, ?_, ?_⟩
      · apply List.ext_getElem
        · simp only [List.length_take, a.property, b.property]
        · intro j hja _
          have hji : j < i := by
            simpa only [List.length_take, a.property, Nat.min_eq_left hi.le] using hja
          simpa only [List.getElem_take] using hbefore j hji
      · rw [List.getD_eq_getElem _ _ hai]
        exact hfalse
      · rw [List.getD_eq_getElem _ _ hbi]
        exact htrue
  · rintro ⟨i, hi, htake, hfalse, htrue⟩
    have hai : i < a.val.length := by simpa only [a.property] using hi
    have hbi : i < b.val.length := by simpa only [b.property] using hi
    apply List.lt_iff_exists.mpr
    refine Or.inr ⟨i, hai, hbi, ?_, ?_⟩
    · intro j hj
      have hja : j < (a.val.take i).length := by
        simpa only [List.length_take, a.property, Nat.min_eq_left hi.le] using hj
      have hjb : j < (b.val.take i).length := by
        simpa only [List.length_take, b.property, Nat.min_eq_left hi.le] using hj
      have heq := congrArg (fun bits : List Bool => bits.getD j false) htake
      rw [List.getD_eq_getElem _ _ hja, List.getD_eq_getElem _ _ hjb] at heq
      simpa only [List.getElem_take] using heq
    · apply Bool.lt_iff.mpr
      rw [List.getD_eq_getElem _ _ hai] at hfalse
      rw [List.getD_eq_getElem _ _ hbi] at htrue
      exact ⟨hfalse, htrue⟩

end RangeAvoidance
