import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Summing finitely many changes of a piecewise constant function -/

namespace PolynomialSystems

open scoped BigOperators

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Endpoint variation is the sum of the jumps across the finitely many
interior events. The jump convention is the value on the left minus
the value on the right. -/
theorem ordered_finite_jumps_sum (V weight : K → ℤ) (events : Finset K)
    {a b : K} (hab : a ≤ b) (hinside : ∀ r ∈ events, a < r ∧ r < b)
    (hflat : ∀ {x y : K}, a ≤ x → x ≤ y → y ≤ b →
      (∀ r ∈ events, r < x ∨ y < r) → V x = V y)
    (hjump : ∀ r ∈ events, ∃ δ > 0, ∀ {x y : K},
      r - δ < x → x < r → r < y → y < r + δ →
      V x - V y = weight r) :
    V a - V b = ∑ r ∈ events, weight r := by
  classical
  induction events using Finset.eraseInduction generalizing a with
  | _ events ih =>
    rcases events.eq_empty_or_nonempty with rfl | hne
    · have he := hflat (x := a) (y := b) le_rfl hab le_rfl (by simp)
      rw [he, sub_self, Finset.sum_empty]
    · let r := events.min' hne
      have hr : r ∈ events := events.min'_mem hne
      have hR := hinside r hr
      obtain ⟨δ, hδ, hlocal⟩ := hjump r hr
      let remaining := events.erase r
      have h_after (z : K) (hz : z ∈ remaining) : r < z := by
        have hz' := Finset.mem_erase.mp hz
        exact lt_of_le_of_ne (events.min'_le z hz'.2) hz'.1.symm
      let bound := if h : remaining.Nonempty then remaining.min' h else b
      have hr_bound : r < bound := by
        by_cases h : remaining.Nonempty
        · simpa only [bound, dite_eq_left h] using h_after _ (remaining.min'_mem h)
        · simpa only [bound, dite_eq_right h] using hR.2
      have hb_bound : bound ≤ b := by
        by_cases h : remaining.Nonempty
        · have hmem : remaining.min' h ∈ events :=
            Finset.mem_of_mem_erase (remaining.min'_mem h)
          simpa only [bound, dite_eq_left h] using (hinside _ hmem).2.le
        · simp only [bound, dite_eq_right h, le_refl]
      have h_bound (z : K) (hz : z ∈ remaining) : bound ≤ z := by
        have h : remaining.Nonempty := ⟨z, hz⟩
        simpa only [bound, dite_eq_left h] using remaining.min'_le z hz
      let x := (max a (r - δ) + r) / 2
      let y := (min bound (r + δ) + r) / 2
      have hmax : max a (r - δ) < r := max_lt hR.1 (by linarith)
      have hmin : r < min bound (r + δ) := lt_min hr_bound (by linarith)
      have hax : a ≤ x := by dsimp [x]; linarith [le_max_left a (r - δ)]
      have hxr : x < r := by dsimp [x]; linarith
      have hxl : r - δ < x := by dsimp [x]; linarith [le_max_right a (r - δ)]
      have hry : r < y := by dsimp [y]; linarith
      have hyb' : y < bound := by dsimp [y]; linarith [min_le_left bound (r + δ)]
      have hyr : y < r + δ := by dsimp [y]; linarith [min_le_right bound (r + δ)]
      have hyb : y ≤ b := hyb'.le.trans hb_bound
      have hV : V a = V x :=
        hflat le_rfl hax (hxr.trans hR.2).le fun z hz => Or.inr (hxr.trans_le (events.min'_le z hz))
      have hrest_inside : ∀ z ∈ remaining, y < z ∧ z < b := by
        intro z hz
        exact ⟨hyb'.trans_le (h_bound z hz), (hinside z (Finset.mem_of_mem_erase hz)).2⟩
      have hrest_flat : ∀ {x' y' : K}, y ≤ x' → x' ≤ y' → y' ≤ b →
          (∀ z ∈ remaining, z < x' ∨ y' < z) → V x' = V y' := by
        intro x' y' hxx hxy hyy hnone
        apply hflat ((hR.1.trans hry).le.trans hxx) hxy hyy
        intro z hz
        by_cases he : z = r
        · exact Or.inl (he ▸ hry.trans_le hxx)
        · exact hnone z (Finset.mem_erase.mpr ⟨he, hz⟩)
      have hrest := ih r hr (a := y) hyb hrest_inside hrest_flat
        (fun z hz => hjump z (Finset.mem_of_mem_erase hz))
      change V y - V b = ∑ z ∈ remaining, weight z at hrest
      have hsum : (∑ z ∈ events, weight z) = weight r + ∑ z ∈ remaining, weight z := by
        have hs : (∑ z ∈ insert r remaining, weight z) =
            weight r + ∑ z ∈ remaining, weight z :=
          Finset.sum_insert (by simp [remaining])
        simpa only [remaining, Finset.insert_erase hr] using hs
      have hj := hlocal hxl hxr hry hyr
      rw [hsum, hV]
      omega

end PolynomialSystems
