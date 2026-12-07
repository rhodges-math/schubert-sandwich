import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelScheduleFamily

/-! # Read a padded schedule family's exact initial block word -/

namespace RelativizedClasses

/-- The packed bit is precisely the addressed bit of the selected member's zero layer. -/
theorem parallelScheduleInputs_at {family : ℕ → LayerSchedule} {blocks width depth : ℕ}
    (hwidth : ∀ b : Fin blocks, (family b.val).width = width)
    (hdepth : ∀ b : Fin blocks, (family b.val).depth = depth)
    (inputs : ∀ b : Fin blocks, Fin (family b.val).literalCount → Bool)
    (block : Fin blocks) (bit : Fin width) :
    parallelScheduleInputs inputs ⟨block.val * width + bit.val, block_address_lt block bit⟩ =
      (family block.val).contents (inputs block) 0 bit.val := by
  have h := parallelScheduleFamily_contents hwidth hdepth inputs 0 block bit
  change (if h : block.val * width + bit.val < blocks * width then
    parallelScheduleInputs inputs ⟨_, h⟩ else false) = _ at h
  rwa [dite_eq_left (block_address_lt block bit)] at h

end RelativizedClasses
