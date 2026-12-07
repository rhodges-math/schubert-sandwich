import SchubertSandwich.Paper.ConditionalBox.ChartSlabFeasible
import SchubertSandwich.Paper.ConditionalBox.SlabAlgebraicLift
import SchubertSandwich.Paper.ConditionalBox.SlabIntervals
import SchubertSandwich.Paper.ConditionalTargetLiftProjection

/-! # Reading the chart, normal, and offset from the bounded lift -/

noncomputable section

namespace Sandwich

open MvPolynomial RealAlgebraicSets Set Schubert.FinPermutation

local notation "d[" n "]" => (2 * (n * n))

/-- Read a lift's original coordinates in the order needed by the restricted chart. -/
def TargetChart.slabCoordinates {n dim : ℕ} (c : TargetChart n)
    (original : BoxSlabCoordinates d[n] → Fin dim) : TargetSlabOriginal c.Free d[n] → Fin dim
  | .inl i => original (.inl i.val)
  | .inr (.inl i) => original (.inr (.inr i))
  | .inr (.inr i) => original (.inr (.inl i))

variable {n : ℕ} (c : TargetChart n) (u v w : Equiv.Perm (Fin n))
  (bal : length w = length u + length v) {p : Fin d[n] → MvPolynomial (Fin d[n]) ℝ}
  (hMap : slabBoxRationalMap p = targetBoxMap c.negative u v w bal)
  {box : TargetSlab d[n]} {τ : ℝ}
  (L : BoxSlabAlgebraicLift (slabBoxRationalMap p) box TargetChart.slabRadial c.slabFace τ)

include hMap

private theorem slabLift_feasible (z : EuclideanSpace ℝ (Fin L.dimension))
    (hz : z ∈ algebraicZeroSet L.polynomial) :
    z.ofLp ∘ L.original ∈ slabBoxFeasible (targetBoxMap c.negative u v w bal)
      box TargetChart.slabRadial c.slabFace τ := by
  rw [← hMap, ← L.projects_eq]
  exact mem_image_of_mem _ hz

/-- Along the lifted zero set the free chart variables, normal, and offsets
satisfy the local constraints used in the differential estimate. -/
theorem TargetChart.slabLift_local [DecidableEq c.Free]
    (z : EuclideanSpace ℝ (Fin L.dimension)) (hz : z ∈ algebraicZeroSet L.polynomial) :
    let coord := c.slabCoordinates L.original
    let x := fun i => z (coord (.inl i))
    let η := fun i => z (coord (.inr (.inl i)))
    let offset := fun i => z (coord (.inr (.inr i)))
    x ∈ c.domain ∧ c.AdmissibleNormal (c.map u v w bal) x τ η ∧
      (∀ i, box.lower i ≤ |η i| ∧ |η i| ≤ box.upper i) ∧
      ∀ i ≠ box.pivot, c.map u v w bal x i = box.center i + box.halfWidth i * offset i := by
  have h := (c.slabBoxFeasible_iff u v w bal box τ _).mp (slabLift_feasible c u v w bal hMap L z hz)
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

/-- The image of the lifted polynomial zero set is exactly the union of
the projected coordinate intervals for admissible chart normals. -/
theorem TargetChart.slabLift_output_image [DecidableEq c.Free] (hbox : box.Valid) (hτ : 0 ≤ τ) :
    (fun z : EuclideanSpace ℝ (Fin L.dimension) =>
      targetSlabOutput box (c.map u v w bal) τ (z.ofLp ∘ c.slabCoordinates L.original)) ''
        algebraicZeroSet L.polynomial = box.admissibleProjection c (c.map u v w bal) τ := by
  ext y
  rw [TargetSlab.mem_admissibleProjection hbox c (c.map u v w bal) hτ]
  constructor
  · rintro ⟨z, hz, rfl⟩
    let s := z.ofLp ∘ L.original
    have hs := slabLift_feasible c u v w bal hMap L z hz
    obtain ⟨_, hx, hn, hbins, hoff, hcoord⟩ := (c.slabBoxFeasible_iff u v w bal box τ s).mp hs
    exact ⟨c.slabFreePoint s, hx, slabBoxNormal s, hn, hbins, slabBoxOffset s, hoff, hcoord, rfl⟩
  · rintro ⟨x, hx, η, hn, hbins, offset, hoff, hcoord, hy⟩
    let s : BoxSlabCoordinates d[n] → ℝ := Sum.elim (c.coordinate x) (Sum.elim offset η)
    have hfree : c.slabFreePoint s = x := funext (c.coordinate_free x)
    have hs : s ∈ slabBoxFeasible (targetBoxMap c.negative u v w bal)
        box TargetChart.slabRadial c.slabFace τ := by
      apply (c.slabBoxFeasible_iff u v w bal box τ s).mpr
      dsimp only
      rw [hfree]
      exact ⟨rfl, hx, hn, hbins, hoff, hcoord⟩
    rw [← hMap, ← L.projects_eq] at hs
    obtain ⟨z, hz, hzread⟩ := hs
    refine ⟨z, hz, ?_⟩
    change c.map u v w bal (c.slabFreePoint (z.ofLp ∘ L.original)) box.pivot +
      τ * slabBoxOffset (z.ofLp ∘ L.original) box.pivot = y
    change z.ofLp ∘ L.original = s at hzread
    rw [hzread, hfree]
    exact hy.symm

end Sandwich
