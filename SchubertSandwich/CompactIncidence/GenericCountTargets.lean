import SchubertSandwich.CompactIncidence.RealEvaluationFibers
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Almost-everywhere and dense coefficient-count targets

The imaginary-coordinate counting theorem gives the count below the cutoff.
Removing the remaining angular seam images identifies these fibers with the
regular lifted fibers and gives a full-measure subset dense in the target box.
-/

noncomputable section

namespace CompactIncidence

open FlagVarieties Schubert Schubert.FinPermutation SchubertIntersections MeasureTheory
open scoped Classical

/-- The generic targets: finite, regular, interior active fibers of coefficient size. -/
def schubertCountTargets {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) : Set (Fin (2 * (n * n)) → ℝ) :=
  {y | y ∈ targetBox n ∧ (schubertActiveFiber u v w hbalanced y).Finite ∧
    Nat.card (schubertActiveFiber u v w hbalanced y) = schubertCoefficient u v w ∧
    ∀ x ∈ schubertActiveFiber u v w hbalanced y,
      (fderiv ℝ (schubertCoords u v w hbalanced) x).det ≠ 0 ∧ ∀ i, 0 < x i ∧ x i < 1}

/-- Almost every target-box point has a finite regular active fiber of coefficient size. -/
theorem ae_mem_schubertCountTargets {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) (hn : 2 ≤ n) :
    ∀ᵐ y ∂volume.restrict (targetBox n), y ∈ schubertCountTargets u v w hbalanced := by
  have hcount := evIm_fiber_ae_card hn u v w hbalanced
  have hregular := ae_finite_schubertActiveFiber u v w hbalanced (by omega)
  have hmem := ae_restrict_mem (μ := volume) (isOpen_targetBox n).measurableSet
  filter_upwards [hmem, hcount, hregular] with y hy hcount hreg
  let e := schubertLiftedDistanceFiberEquiv u v w hbalanced y
    (fun x hx => (hreg.2 x hx).2)
  exact ⟨hy, hreg.1, (Nat.card_congr e).trans hcount.2, hreg.2⟩

/-- The finite regular coefficient-count targets are dense in the target box. -/
theorem targetBox_subset_countTargets_closure {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) (hn : 2 ≤ n) :
    targetBox n ⊆ closure (schubertCountTargets u v w hbalanced) := by
  have hae : ∀ᵐ y ∂volume, y ∈ targetBox n → y ∈ schubertCountTargets u v w hbalanced :=
    (ae_restrict_iff' (isOpen_targetBox n).measurableSet).mp
      (ae_mem_schubertCountTargets u v w hbalanced hn)
  have hdense : Dense {y | y ∈ targetBox n → y ∈ schubertCountTargets u v w hbalanced} :=
    Measure.dense_of_ae hae
  intro y hy
  apply mem_closure_iff.mpr
  intro O hO hyO
  obtain ⟨z, hz, hcount⟩ := (mem_closure_iff.mp (hdense y)) (O ∩ targetBox n)
    (hO.inter (isOpen_targetBox n)) ⟨hyO, hy⟩
  exact ⟨z, hz.1, hcount hz.2⟩

end CompactIncidence
