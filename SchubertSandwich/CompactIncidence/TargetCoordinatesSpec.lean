import SchubertSandwich.CompactIncidence.TargetVolume

/-! # The dyadic target box and its volume -/

namespace CompactIncidence

open MeasureTheory

/-- The dyadic radius specifies the open product box and its exact volume. -/
theorem targetBox_spec (n : ℕ) :
    beta n = ((2 : ℝ) ^ Nat.clog 2 (100 * n))⁻¹ ∧
    targetBox n = Set.pi Set.univ (fun _ => Set.Ioo (-beta n) (beta n)) ∧
    volume.real (targetBox n) = (2 * beta n) ^ (2 * (n * n)) :=
  ⟨rfl, rfl, volume_real_targetBox n⟩

end CompactIncidence
