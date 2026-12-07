import SchubertSandwich.Paper.ConditionalShiftCube

/-! # Recognizing a previously certified root from the current affine solution -/

noncomputable section

namespace Sandwich

/-- The earlier shift has valid radial intervals and the approximate point
is far enough inside the located cube to contain the exact point too. -/
def ShiftedEarlierLocation {d p m : ℕ} (k : Fin m) (radials : ℕ) (margin : ℝ)
    (a : Fin d → ℝ) : Prop :=
  ShiftedRawRadialsFit (p := p) k radials a ∧
    (shiftedCubeAt p k a).Inside margin (shiftedCubeAtLift p k a)

/-- A successful earlier location places any nearby root inside its located cube
after an integer translation of only the angular coordinates. -/
theorem shiftedEarlierLocation_contains {d p m radials : ℕ} (k : Fin m)
    {margin : ℝ} {a x : Fin d → ℝ} (ha : ShiftedEarlierLocation (p := p) k radials margin a)
    (hx : ‖x - a‖ ≤ margin) :
    let Q := shiftedCubeAt p k a
    Q.RadialsFit radials ∧ ∃ (y : Fin d → ℝ) (s : Fin d → ℤ),
      Q.Inside 0 y ∧ (∀ i, i.val < radials → s i = 0) ∧ x = y + fun i => (s i : ℝ) := by
  let Q := shiftedCubeAt p k a
  let s (i : Fin d) := shiftedIntervalIndex (targetRadix p) m k.val (a i) / (2 : ℤ) ^ p
  let g : Fin d → ℝ := fun i => (s i : ℝ)
  let y := x - g
  have ⟨hfit, hrad⟩ := shiftedCubeAt_radial_of_fit k a ha.1
  have hloc : shiftedCubeAtLift p k a = a - g := rfl
  have hsub : y - shiftedCubeAtLift p k a = x - a := by rw [hloc]; dsimp only [y]; abel
  have hnear : ‖y - shiftedCubeAtLift p k a‖ ≤ margin := by rwa [hsub]
  refine ⟨hfit, y, s, ?_, ?_, ?_⟩
  · exact Q.inside_of_norm_sub_le (margin := 0) (by simpa only [zero_add] using ha.2) hnear
  · intro i hi
    have he := hrad i hi
    change a i - (s i : ℝ) = a i at he
    exact_mod_cast sub_eq_self.mp he
  · exact (sub_add_cancel _ _).symm

/-- If two affine solutions approximate the same lifted root up to angles,
the earlier interval locator finds the cube certifying that root. -/
theorem shiftedEarlierLocation_of_certificates {d p m radials : ℕ}
    (Q : ShiftedCubeIndex d p m) (hQ : Q.RadialsFit radials) {margin : ℝ} (hm : 0 ≤ margin)
    {a a' x x' : Fin d → ℝ} (ha : ‖x - a‖ ≤ margin) (ha' : ‖x' - a'‖ ≤ margin)
    (hinside : Q.Inside (3 * margin) a') (s : Fin d → ℤ) (hs : ∀ i, i.val < radials → s i = 0)
    (he : x = x' + fun i => (s i : ℝ)) :
    ShiftedEarlierLocation (p := p) Q.shift radials margin a ∧ shiftedCubeAt p Q.shift a = Q := by
  let g : Fin d → ℝ := fun i => (s i : ℝ)
  let z := a - g
  have hz : a = z + g := (sub_add_cancel _ _).symm
  have hdist : ‖z - a'‖ ≤ 2 * margin := by
    have hsum : z - a' = (a - x) + (x' - a') := by
      dsimp only [z]
      rw [show x = x' + g from he]
      abel
    have hleft : ‖a - x‖ ≤ margin := by rwa [norm_sub_rev]
    rw [hsum]
    exact (norm_add_le _ _).trans (by linarith only [hleft, ha'])
  have hz' : Q.Inside margin z :=
    Q.inside_of_norm_sub_le (by simpa only [show margin + 2 * margin = 3 * margin by ring]
      using hinside) hdist
  have hloc := shiftedCubeAt_of_inside Q z hm hz' s
  change a = z + fun i => (s i : ℝ) at hz
  rw [← hz] at hloc
  refine ⟨⟨?_, ?_⟩, hloc.1⟩
  · intro i hi
    have hz_eq : a i = z i := by simp only [hz, Pi.add_apply, hs i hi, Int.cast_zero, add_zero]
    have hidx : shiftedIntervalIndex (targetRadix p) m Q.shift.val (z i) = (Q.intervals i).val := by
      rw [shiftedIntervalIndex_eq_iff (targetRadix_pos p)]
      have ⟨hl, hu⟩ := hz' i
      exact ⟨by linarith only [hl, hm], by linarith only [hu, hm]⟩
    rw [hz_eq, hidx]
    exact hQ i hi
  · rw [hloc.1, hloc.2]
    exact hz'

end Sandwich
