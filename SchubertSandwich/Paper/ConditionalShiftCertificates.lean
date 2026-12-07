import SchubertSandwich.Paper.ConditionalShiftRegularity
import SchubertSandwich.Paper.DyadicCubeGeometrySpec

/-! # The affine enclosure and the shifted lower-witness test -/

noncomputable section

namespace Sandwich

open CompactIncidence CubeCovers Metric Schubert.FinPermutation Set

/-- The affine inverse solution in the same real lift as the center. -/
def shiftedAffineSolution {d : ℕ} (q : Fin d → ℝ) (data : RationalAffineData d)
    (t : Fin d → ℝ) : Fin d → ℝ :=
  q + data.realInverse (t - data.realValue)

variable {n p : ℕ}

local notation "d" => coordinateDimension n
local notation "X" => (Fin d → ℝ)
local notation "h" => targetRadix p
local notation "m" => shiftedGridCount d
local notation "ρ" => shiftedGridMargin h m
local notation "K" => (coverBound n : ℝ)
local notation "rad" => (fun i : Fin d => Fin.val i < n * (n - 1))

/-- A shifted cube passes the lower test and its affine solution clears every face by (3ρ). -/
def ShiftCertifyingCube (b : ℕ) (q : X) (data : RationalAffineData d) (t : X) : Prop :=
  cubeRetained data ∧ dyadicCubeGood b data ∧ t ∈ dyadicCubeInner b data ∧
    ‖shiftedAffineSolution q data t - q‖ <
      targetRadix b / 2 - 3 * shiftedGridMargin (targetRadix b) m

private theorem shifted_affine_allowance (hn : 0 < n) {τ : ℝ} (hτ : 0 < τ)
    (hsmall : h ≤ τ / (shiftedMeshScale d : ℝ)) (data : RationalAffineData d)
    (hInv : ‖data.realInverse‖ ≤ 2 * (d : ℝ) / τ) :
    ‖data.realInverse‖ * dyadicCubeError n p ≤ ρ := by
  have hh := targetRadix_pos p
  have hm : (0 : ℝ) < m := by unfold shiftedGridCount; positivity
  have hscale := shiftedScale_spec hn hτ hsmall
  have hprod : (2 * (d : ℝ) / τ) * (K * h) ≤ 1 / (4 * m) :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)).trans
      (hscale.1.trans (hscale.2.1.trans hscale.2.2.le))
  calc
    _ ≤ (2 * (d : ℝ) / τ) * dyadicCubeError n p := mul_le_mul_of_nonneg_right hInv (by positivity)
    _ = ((2 * (d : ℝ) / τ) * (K * h)) * (h / 4) := by
      unfold dyadicCubeError
      rw [dyadicCubeSide_cast_targetRadix]
      ring
    _ ≤ (1 / (4 * m)) * (h / 4) := mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = _ := by unfold shiftedGridMargin; field_simp [hm.ne']; ring

variable (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v)

local notation "F" => schubertCoords u v w bal
local notation "D" => schubertBranchMarker u v w bal

/-- The inverse norm and the root enclosure of (6.5) hold in any valid lift of a cube
that contains a true preimage. -/
theorem shiftedCube_root_enclosure (hn : 2 ≤ n) {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hsmall : h ≤ τ / (shiftedMeshScale d : ℝ)) {t : X}
    (havoid : ¬ NearPolarExceptional u v w bal τ t)
    (q : X) (data : RationalAffineData d)
    (hdata : data.Approximates F D q (dyadicCubeEvalError p))
    (hq : ∀ i, rad i → q i ∈ Icc (0 : ℝ) 1) {x : X} (hx : x ∈ closedBall q (h / 2))
    (hroot : F x = t) :
    (∀ a, (τ / (d : ℝ)) * ‖a‖ ≤ ‖fderiv ℝ F q a‖) ∧
      dyadicCubeGood p data ∧ ‖data.realInverse‖ ≤ 2 * (d : ℝ) / τ ∧
      ‖x - shiftedAffineSolution q data t‖ ≤ ‖data.realInverse‖ * dyadicCubeError n p ∧
      ‖data.realInverse‖ * dyadicCubeError n p ≤ ρ := by
  have hn' : 0 < n := by omega
  have hnear : ‖q - x‖ ≤ h := by
    rw [norm_sub_rev]
    exact (mem_closedBall_iff_norm.mp hx).trans (by linarith only [(targetRadix_pos p).le])
  obtain ⟨hlower, hgood, hInv⟩ :=
    shiftedCube_inverse_condition u v w bal hn' hτ hsmall havoid hroot hnear hq data hdata
  have hm := shiftedMesh_admissible hn' hτ₁ hsmall
  have hx' : x ∈ closedBall q ((dyadicCubeSide p : ℝ) / 2) := by
    rwa [dyadicCubeSide_cast_targetRadix]
  have he := dyadicAffineSolutionError_spec n p hn hm u v w bal q data hdata hgood t x hx'
  change ‖newtonMap F (data.realEquiv hgood.1) t x - shiftedAffineSolution q data t‖ ≤
    ‖data.realInverse‖ * dyadicCubeError n p at he
  rw [newtonMap, hroot, sub_self, map_zero, sub_zero] at he
  exact ⟨hlower, hgood, hInv, he, shifted_affine_allowance hn' hτ hsmall data hInv⟩

/-- A positive preimage clearing all the faces by (4ρ) certifies its cube. -/
theorem shiftedCube_certifies_of_root (hn : 2 ≤ n) {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hsmall : h ≤ τ / (shiftedMeshScale d : ℝ)) {t : X}
    (havoid : ¬ NearPolarExceptional u v w bal τ t)
    (q : X) (data : RationalAffineData d)
    (hdata : data.Approximates F D q (dyadicCubeEvalError p))
    (hq : ∀ i, rad i → q i ∈ Icc (0 : ℝ) 1) {x : X}
    (hdeep : ‖x - q‖ < h / 2 - 4 * ρ)
    (hroot : F x = t) (hpos : D x < 1 / 2) :
    ShiftCertifyingCube p q data t := by
  have hρ : 0 ≤ ρ := div_nonneg (targetRadix_pos p).le (by positivity)
  have hx : x ∈ closedBall q (h / 2) := mem_closedBall_iff_norm.mpr (by linarith only [hdeep, hρ])
  have hx' : x ∈ closedBall q ((dyadicCubeSide p : ℝ) / 2) := by
    rwa [dyadicCubeSide_cast_targetRadix]
  obtain ⟨_, hgood, _, he, hρInv⟩ :=
    shiftedCube_root_enclosure u v w bal hn hτ hτ₁ hsmall havoid q data hdata hq hx hroot
  have hdist : ‖shiftedAffineSolution q data t - x‖ ≤ ρ := by
    rw [norm_sub_rev]
    exact he.trans hρInv
  have hmargin : ‖shiftedAffineSolution q data t - q‖ < h / 2 - 3 * ρ := by
    have htriangle := norm_sub_le_norm_sub_add_norm_sub (shiftedAffineSolution q data t) x q
    linarith only [htriangle, hdist, hdeep]
  have hn' : 0 < n := by omega
  have hret := retained_of_small_marker_dyadic hn u v w bal p q
    (shiftedMesh_admissible hn' hτ₁ hsmall) data hdata hx' hpos
  refine ⟨hret, hgood, ?_, hmargin⟩
  rw [dyadicCubeInner, dite_eq_left hgood.1]
  apply mem_innerSet_iff.mpr
  change ‖data.realInverse (t - data.realValue)‖ <
    (dyadicCubeSide p : ℝ) / 2 - 2 * ‖data.realInverse‖ * dyadicCubeError n p
  rw [dyadicCubeSide_cast_targetRadix]
  simp only [shiftedAffineSolution, add_sub_cancel_left] at hmargin
  calc
    _ < h / 2 - 3 * ρ := hmargin
    _ ≤ _ := by rw [mul_assoc]; linarith only [hρInv, hρ]

/-- A certifying cube contains a unique true preimage, below the distance cutoff and
within one margin of its affine solution. -/
theorem shiftedCube_certifies_root (hn : 2 ≤ n) {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hsmall : h ≤ τ / (shiftedMeshScale d : ℝ)) {t : X}
    (ht : t ∈ targetBox n) (havoid : ¬ NearPolarExceptional u v w bal τ t)
    (q : X) (data : RationalAffineData d)
    (hdata : data.Approximates F D q (dyadicCubeEvalError p))
    (hq : ∀ i, rad i → q i ∈ Icc (0 : ℝ) 1) (hcert : ShiftCertifyingCube p q data t) :
    ∃ x ∈ ball q (h / 2), F x = t ∧ D x < 1 / 2 ∧
      ‖x - shiftedAffineSolution q data t‖ ≤ ρ ∧
      ∀ y ∈ closedBall q (h / 2), F y = t → y = x := by
  obtain ⟨hret, hgood, hinner, _⟩ := hcert
  have hn' : 0 < n := by omega
  have hm := shiftedMesh_admissible hn' hτ₁ hsmall
  obtain ⟨x, hx, hroot, huniq⟩ :=
    schubert_dyadic_core_unique_root hn u v w bal p q hm data hdata hgood hinner
  have hx' : x ∈ ball q (h / 2) := by
    simpa only [dyadicCubeSide_cast_targetRadix] using hx
  have houter : t ∈ dyadicCubeOuter p data :=
    hroot ▸ schubert_image_mem_dyadicCubeOuter hn u v w bal p q hm data hdata
      (ball_subset_closedBall hx)
  have hpos := retained_dyadic_outer_active hn hm u v w bal q data hdata hret ht houter
    x (ball_subset_closedBall hx)
  obtain ⟨_, _, _, he, hρInv⟩ :=
    shiftedCube_root_enclosure u v w bal hn hτ hτ₁ hsmall havoid q data hdata hq
      (ball_subset_closedBall hx') hroot
  refine ⟨x, hx', hroot, hpos, he.trans hρInv, fun y hy hyroot => huniq y ?_ hyroot⟩
  rwa [dyadicCubeSide_cast_targetRadix]

end Sandwich
