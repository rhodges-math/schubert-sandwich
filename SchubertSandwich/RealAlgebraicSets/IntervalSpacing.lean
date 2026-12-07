import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-! # Cardinality of separated points in a bounded interval -/

namespace RealAlgebraicSets

/-- An interval of width at most `M * ρ` contains at most `M + 1`
members of a finite set with distinct members separated by at least `ρ`. -/
theorem card_le_of_interval_spacing {s : Finset ℝ} {a b ρ : ℝ} {M : ℕ}
    (hρ : 0 < ρ) (hwidth : b - a ≤ M * ρ)
    (hmem : ∀ x ∈ s, a ≤ x ∧ x ≤ b)
    (hgap : ∀ x ∈ s, ∀ y ∈ s, x < y → ρ ≤ y - x) :
    s.card ≤ M + 1 := by
  let pos (x : ℝ) := (x - a) / ρ
  let slot (x : ℝ) := ⌊pos x⌋₊
  have hpos (x : ℝ) (hx : x ∈ s) : 0 ≤ pos x :=
    div_nonneg (sub_nonneg.mpr (hmem x hx).1) hρ.le
  have hslot (x : ℝ) (hx : x ∈ s) : slot x ≤ M := by
    have hb : pos x ≤ (M : ℝ) :=
      (div_le_iff₀ hρ).2 ((sub_le_sub_right (hmem x hx).2 a).trans hwidth)
    simpa only [slot, Nat.floor_natCast] using Nat.floor_mono hb
  have hne (x : ℝ) (hx : x ∈ s) (y : ℝ) (hy : y ∈ s) (hlt : x < y) :
      slot x ≠ slot y := by
    intro heq
    have hsep : pos x + 1 ≤ pos y := by
      have hxy : x - a + ρ ≤ y - a := by linarith [hgap x hx y hy hlt]
      have hdiv := div_le_div_of_nonneg_right hxy hρ.le
      simpa only [pos, add_div, div_self hρ.ne'] using hdiv
    have hleft : (slot x : ℝ) ≤ pos x := Nat.floor_le (hpos x hx)
    have hright : pos y < (slot y : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [← heq] at hright
    linarith
  have hcard : s.card ≤ (Finset.range (M + 1)).card :=
    Finset.card_le_card_of_injOn slot
      (fun x hx => Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hslot x hx))) (by
        intro x hx y hy heq
        rcases lt_trichotomy x y with h | rfl | h
        · exact False.elim (hne x hx y hy h heq)
        · rfl
        · exact False.elim (hne y hy x hx h heq.symm))
  simpa only [Finset.card_range] using hcard

end RealAlgebraicSets
