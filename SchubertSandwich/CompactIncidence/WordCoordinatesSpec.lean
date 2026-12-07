import SchubertSandwich.CompactIncidence.DiskWordRecovery
import SchubertSandwich.CompactIncidence.DiskImage

/-! # Complete word coordinates of reduced disk products

Every reduced word covers its Schubert variety. Nonzero parameters give open-cell flags;
penultimate flag recovery and the first-column ratio recover normalized polar coordinates.
-/

noncomputable section

namespace CompactIncidence

open FlagVarieties SchubertIntersections Schubert.FinPermutation

/-- The complete reduced-word image, cell membership and normalized-coordinate uniqueness. -/
theorem wordCoordinates_spec :
  (∀ (n : ℕ), 2 ≤ n → ∀ A : List (Fin (n - 1)),
    let σ := applyRightAdjacentWord (A.map adjacentPositionOfIndex) (Equiv.refl (Fin n))
    σ.length = A.length →
      diskWordFlag A.get '' {z : Fin A.length → ℂ | ∀ i, ‖z i‖ ≤ 1} = schubertSet σ ∧
      (∀ z : Fin A.length → ℂ, (∀ i, z i ≠ 0 ∧ ‖z i‖ ≤ 1) →
        diskWordFlag A.get z ∈ Set.range (cellFlag (R := ℂ) σ)) ∧
      Set.InjOn (diskWordFlag A.get) {z : Fin A.length → ℂ | ∀ i, z i ≠ 0 ∧ ‖z i‖ < 1} ∧
      ∀ r θ s φ : Fin A.length → ℝ,
        (∀ i, 0 < r i ∧ r i < 1 ∧ θ i ∈ Set.Ico 0 1) →
        (∀ i, 0 < s i ∧ s i < 1 ∧ φ i ∈ Set.Ico 0 1) →
        diskWordFlag A.get (fun i => (r i : ℂ) *
            Complex.exp (((2 * Real.pi * θ i : ℝ) : ℂ) * Complex.I)) =
          diskWordFlag A.get (fun i => (s i : ℂ) *
            Complex.exp (((2 * Real.pi * φ i : ℝ) : ℂ) * Complex.I)) →
        r = s ∧ θ = φ) ∧
  ∀ (n : ℕ), 2 ≤ n → ∀ a : Fin 0 → Fin (n - 1),
    diskWord a Fin.elim0 = 1 ∧
      ∃! z : Fin 0 → ℂ, (∀ i, ‖z i‖ ≤ 1) ∧
        diskWordFlag a z = diskWordFlag a Fin.elim0 := by
  classical
  constructor
  · intro n _ A
    dsimp only
    intro hred
    have hword : List.ofFn (fun i : Fin A.length => adjacentPositionOfIndex (A.get i)) =
        A.map adjacentPositionOfIndex := by
      change List.ofFn (adjacentPositionOfIndex ∘ A.get) = _
      rw [← List.map_ofFn, List.ofFn_get]
    have hred' : (applyRightAdjacentWord
        (List.ofFn (fun i => adjacentPositionOfIndex (A.get i))) (Equiv.refl (Fin n))).length =
        A.length := by rwa [hword]
    refine ⟨diskWordFlag_closedImage_eq_schubertSet A hred, ?_, ?_, ?_⟩
    · intro z hz
      rw [← hword]
      exact diskWordFlag_mem_cell A.get z hred' (fun i => (hz i).1)
    · exact diskWordFlag_inj_by_recovery A.length A.get hred'
    · intro r θ s φ hr hs heq
      exact diskWordFlag_polar_unique A.get hred' r θ s φ hr hs heq
  · intro n _ a
    refine ⟨diskWord_nil a Fin.elim0, Fin.elim0, ⟨?_, rfl⟩, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro z _
      exact Subsingleton.elim _ _

end CompactIncidence
