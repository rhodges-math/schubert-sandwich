import SchubertSandwich.CompactIncidence.PolarEvaluationFibers
import SchubertSandwich.CompactIncidence.UnitaryChartHaarDensity
import SchubertSandwich.CompactIncidence.RegularFibers

/-! # Counting the fibers below the squared-distance threshold

Inside the target box the cutoff chooses exactly the positive target chart.
Haar-almost-everywhere fiber counts therefore transfer to Lebesgue-almost
everywhere counts. A normalized lift compares the counts with the cube
used in the witness construction.
-/

noncomputable section

namespace CompactIncidence

open Schubert.FinPermutation SchubertIntersections Set MeasureTheory

/-- The imaginary-coordinate fiber with squared distance less than one half. -/
def evImDistanceFiber {n : ℕ} (u v w : Equiv.Perm (Fin n)) (t : Fin (2 * (n * n)) → ℝ) :
    Set (PolarParameterSpace (schubertWords u v w)) :=
  {ω | evIm u v w ω = t ∧ distISq u v w ω < (1 / 2 : ℝ)}

/-- Inside the box the squared-distance condition gives the ordinary positive target fiber. -/
theorem evImDistanceFiber_eq_evSchubFiber {n : ℕ} (hn : 0 < n)
    (u v w : Equiv.Perm (Fin n)) (t : targetBox n) :
    evImDistanceFiber u v w t.val = evSchubFiber u v w (positiveUnitaryChart hn t) := by
  ext ω
  let G := evSchub u v w ω
  change (targetCoords (G.1.val, G.2.val) = t.val ∧
    squaredIdentityDistance G.1.val + squaredIdentityDistance G.2.val < (1 / 2 : ℝ)) ↔
      G = positiveUnitaryChart hn t
  rw [positiveTargetChart_gated_iff hn t.property G.1.prop G.2.prop]
  constructor
  · intro h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  · exact congrArg (fun H : UnitaryPair n => (H.1.val, H.2.val))

/-- Almost every point of the target box has the generic Schubert count below the cutoff. -/
theorem evIm_fiber_ae_card {n : ℕ} (hn : 2 ≤ n)
    (u v w : Equiv.Perm (Fin n)) (hb : length w = length u + length v) :
    ∀ᵐ t ∂volume.restrict (targetBox n),
      (evImDistanceFiber u v w t).Finite ∧
        Nat.card (evImDistanceFiber u v w t) = schubertCoefficient u v w := by
  have hnpos : 0 < n := by omega
  have hcount : ∀ᵐ G ∂unitaryPairHaar n, (evSchubFiber u v w G).Finite ∧
      Nat.card (evSchubFiber u v w G) = schubertCoefficient u v w :=
    (evSchub_fiber_ae hn u v w hb).mono fun _ h => ⟨h.1, h.2.1⟩
  apply (ae_restrict_iff_subtype (isOpen_targetBox n).measurableSet).mpr
  filter_upwards [ae_positiveUnitaryChart_of_density hnpos hcount] with t ht
  rw [evImDistanceFiber_eq_evSchubFiber hnpos u v w t]
  exact ht

/-- The positive-branch chart transfers Haar counts to Lebesgue counts with
a smooth, strictly positive density. -/
theorem evIm_genericFiberCount_spec {n : ℕ} (hn : 2 ≤ n)
    (u v w : Equiv.Perm (Fin n)) (hb : length w = length u + length v) :
    let hnpos : 0 < n := by omega
    (∀ᵐ t ∂volume.restrict (targetBox n),
      (evImDistanceFiber u v w t).Finite ∧
        Nat.card (evImDistanceFiber u v w t) = schubertCoefficient u v w) ∧
    (∃ j : (Fin (2 * (n * n)) → ℝ) → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) j (targetBox n) ∧
      (∀ x ∈ targetBox n, 0 < j x) ∧
      (unitaryPairHaar n).restrict (range (positiveUnitaryChart hnpos)) =
        Measure.map (positiveUnitaryChart hnpos)
          (Measure.comap (Subtype.val : targetBox n → Fin (2 * (n * n)) → ℝ)
            (volume.withDensity fun x => ENNReal.ofReal (j x)))) :=
  ⟨evIm_fiber_ae_card hn u v w hb, positiveUnitaryChart_haarDensity (by omega)⟩

/-- Away from the seam images, wrapping the real cube preserves the complete
squared-distance fiber without multiplicity. -/
def schubertLiftedDistanceFiberEquiv {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v) (t : Fin (2 * (n * n)) → ℝ)
    (hinterior : ∀ x ∈ schubertActiveFiber u v w hb t, ∀ k, 0 < x k ∧ x k < 1) :
    schubertActiveFiber u v w hb t ≃ evImDistanceFiber u v w t where
  toFun x := ⟨wrapSchubertSource u v w hb x.val x.prop.1, by
    change evIm u v w _ = t ∧ distISq u v w _ < (1 / 2 : ℝ)
    rw [evIm_wrap, distISq_wrap]
    exact x.prop.2⟩
  invFun ω := ⟨schubertPolarLift u v w hb ω.val, by
    let x := schubertPolarLift u v w hb ω.val
    have hx : x ∈ Icc 0 1 := schubertPolarLift_mem_Icc u v w hb ω.val
    have him := evIm_wrap u v w hb x hx
    have hds := distISq_wrap u v w hb x hx
    rw [wrapSchubertSource_schubertPolarLift u v w hb ω.val] at him hds
    exact ⟨hx, him.symm.trans ω.prop.1, hds ▸ ω.prop.2⟩⟩
  left_inv x := Subtype.ext (schubertPolarLift_wrap_of_mem_Ico u v w hb x.val x.prop.1
    (fun k => ⟨(hinterior x.val x.prop k).1.le, (hinterior x.val x.prop k).2⟩))
  right_inv ω := Subtype.ext (wrapSchubertSource_schubertPolarLift u v w hb ω.val)

end CompactIncidence
