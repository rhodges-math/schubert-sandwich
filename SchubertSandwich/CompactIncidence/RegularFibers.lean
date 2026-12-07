import SchubertSandwich.CompactIncidence.ExceptionalValues
import SchubertSandwich.CompactIncidence.BranchSeparation
import SchubertSandwich.CompactIncidence.PositiveTargetChart
import Mathlib.Data.Set.Card
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.DiscreteSubset

/-! # Compact and finite regular active fibers

The numerical branch gap identifies the strict gate with a closed gate over the
target box. Compactness and the inverse function theorem then give finite regular fibers.
-/

namespace CompactIncidence

open Set MeasureTheory
open Schubert.FinPermutation
open scoped Classical Matrix.Norms.Frobenius

/-- The closed-source coordinate fiber with the active branch cutoff. -/
def schubertActiveFiber {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) (y : Fin (2 * (n * n)) → ℝ) :
    Set (Fin (2 * (n * n)) → ℝ) :=
  {x | x ∈ Icc 0 1 ∧ schubertCoords u v w hbalanced x = y ∧
    schubertBranchMarker u v w hbalanced x < (1 / 2 : ℝ)}

/-- Over the target box the strict active fiber equals the corresponding closed-gate fiber. -/
theorem schubertActiveFiber_eq_closed {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) (hn : 0 < n)
    {y : Fin (2 * (n * n)) → ℝ} (hy : y ∈ targetBox n) :
    schubertActiveFiber u v w hbalanced y =
      Icc 0 1 ∩ {x | schubertCoords u v w hbalanced x = y} ∩
        {x | schubertBranchMarker u v w hbalanced x ≤ (1 / 2 : ℝ)} := by
  ext x
  constructor
  · rintro ⟨hcube, hvalue, hmarker⟩
    exact ⟨⟨hcube, hvalue⟩, hmarker.le⟩
  · rintro ⟨⟨hcube, hvalue⟩, hmarker⟩
    refine ⟨hcube, hvalue, ?_⟩
    have hnear : Metric.infDist
        (WithLp.toLp 2 (targetCoords (schubertIncidence u v w hbalanced x)))
        (WithLp.toLp 2 '' targetBox n) ≤ 1 / 100 := by
      change Metric.infDist (WithLp.toLp 2 (schubertCoords u v w hbalanced x)) _ ≤ _
      rw [hvalue, Metric.infDist_zero_of_mem (Set.mem_image_of_mem _ hy)]
      norm_num
    obtain ⟨hfirst, hsecond⟩ := schubertIncidence_mem_unitaryGroup u v w hbalanced x
    rcases targetBox_branch_alternative hn hfirst hsecond hnear with hsmall | hlarge
    · exact lt_trans hsmall (by norm_num)
    · change squaredIdentityDistance (schubertIncidence u v w hbalanced x).1 +
        squaredIdentityDistance (schubertIncidence u v w hbalanced x).2 ≤ (1 / 2 : ℝ)
        at hmarker
      linarith

/-- Every active fiber over the target box is compact. -/
theorem isCompact_schubertActiveFiber {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) (hn : 0 < n)
    {y : Fin (2 * (n * n)) → ℝ} (hy : y ∈ targetBox n) :
    IsCompact (schubertActiveFiber u v w hbalanced y) := by
  rw [schubertActiveFiber_eq_closed u v w hbalanced hn hy]
  have hcompact : IsCompact (Icc (0 : Fin (2 * (n * n)) → ℝ) 1 ∩
      {x | schubertCoords u v w hbalanced x = y}) :=
    isCompact_Icc.inter_right
      (isClosed_eq (contDiff_schubertCoords 0 u v w hbalanced).continuous continuous_const)
  exact hcompact.inter_right (isClosed_le
    (contDiff_schubertBranchMarker 0 u v w hbalanced).continuous continuous_const)

/-- A regular active fiber of the Schubert coordinate map is discrete. -/
theorem isDiscrete_schubertActiveFiber {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) (y : Fin (2 * (n * n)) → ℝ)
    (hregular : ∀ x ∈ schubertActiveFiber u v w hbalanced y,
      (fderiv ℝ (schubertCoords u v w hbalanced) x).det ≠ 0) :
    IsDiscrete (schubertActiveFiber u v w hbalanced y) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  let A := fderiv ℝ (schubertCoords u v w hbalanced) x
  let e := A.toContinuousLinearEquivOfDetNeZero (hregular x hx)
  have hstrict : HasStrictFDerivAt (schubertCoords u v w hbalanced)
      (e : (Fin (2 * (n * n)) → ℝ) →L[ℝ] (Fin (2 * (n * n)) → ℝ)) x := by
    simpa only [e, A, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] using
      (contDiff_schubertCoords 1 u v w hbalanced).hasStrictFDerivAt (by norm_num)
  let chart := hstrict.toOpenPartialHomeomorph (schubertCoords u v w hbalanced)
  refine ⟨chart.source, chart.open_source, ?_⟩
  ext z
  constructor
  · rintro ⟨hzchart, hzf⟩
    apply mem_singleton_iff.mpr
    apply chart.injOn hzchart hstrict.mem_toOpenPartialHomeomorph_source
    exact hzf.2.1.trans hx.2.1.symm
  · intro hz
    obtain rfl := mem_singleton_iff.mp hz
    exact ⟨hstrict.mem_toOpenPartialHomeomorph_source, hx⟩

/-- Every regular active fiber over the target box is finite. -/
theorem finite_schubertActiveFiber {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) (hn : 0 < n)
    {y : Fin (2 * (n * n)) → ℝ} (hy : y ∈ targetBox n)
    (hregular : ∀ x ∈ schubertActiveFiber u v w hbalanced y,
      (fderiv ℝ (schubertCoords u v w hbalanced) x).det ≠ 0) :
    (schubertActiveFiber u v w hbalanced y).Finite :=
  (isCompact_schubertActiveFiber u v w hbalanced hn hy).finite
    (isDiscrete_schubertActiveFiber u v w hbalanced y hregular)

/-- Almost every target-box active fiber is finite, regular, and strictly inside the source cube. -/
theorem ae_finite_schubertActiveFiber {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) (hn : 0 < n) :
    ∀ᵐ y ∂volume.restrict (targetBox n),
      (schubertActiveFiber u v w hbalanced y).Finite ∧
        ∀ x ∈ schubertActiveFiber u v w hbalanced y,
          (fderiv ℝ (schubertCoords u v w hbalanced) x).det ≠ 0 ∧
            ∀ i, 0 < x i ∧ x i < 1 := by
  rw [ae_restrict_iff' (isOpen_targetBox n).measurableSet]
  filter_upwards [ae_schubert_regular_interior u v w hbalanced] with y hregular
  intro hy
  have hregularFiber : ∀ x ∈ schubertActiveFiber u v w hbalanced y,
      (fderiv ℝ (schubertCoords u v w hbalanced) x).det ≠ 0 := by
    intro x hx
    exact (hregular x hx.1 hx.2.1).1
  exact ⟨finite_schubertActiveFiber u v w hbalanced hn hy hregularFiber,
    fun x hx => hregular x hx.1 hx.2.1⟩

end CompactIncidence
