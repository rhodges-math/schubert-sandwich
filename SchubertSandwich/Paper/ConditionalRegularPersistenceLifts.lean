import SchubertSandwich.Paper.ConditionalTargetCharts
import SchubertSandwich.Paper.ConditionalGeometryPolarChart
import SchubertSandwich.CompactIncidence.SchubertEuclideanDerivatives

/-! # Real lifts with arbitrary angular representatives -/

noncomputable section

namespace Sandwich

open CompactIncidence ConditionalCounting Schubert.FinPermutation Set

variable {n : ℕ}

local notation "X" => (Fin (coordinateDimension n) → ℝ)
local notation "rad" => (fun i : Fin (coordinateDimension n) => Fin.val i < n * (n - 1))

private def angularShift (x : X) (i : Fin (coordinateDimension n)) : ℤ :=
  if rad i then 0 else ⌊x i⌋

private def canonicalLift (x : X) : X :=
  x - fun i => (angularShift x i : ℝ)

private theorem canonicalLift_apply_radial (x : X) {i : Fin (coordinateDimension n)}
    (hi : rad i) : canonicalLift x i = x i := by
  simp [canonicalLift, angularShift, hi]

private theorem canonicalLift_apply_angular (x : X) {i : Fin (coordinateDimension n)}
    (hi : ¬ rad i) : canonicalLift x i = Int.fract (x i) := by
  simp only [canonicalLift, Pi.sub_apply, angularShift, ite_eq_right hi, Int.fract]

private theorem canonicalLift_mem_Icc (x : X)
    (hx : ∀ i, rad i → x i ∈ Icc (0 : ℝ) 1) : canonicalLift x ∈ Icc 0 1 := by
  have h (i : Fin (coordinateDimension n)) : canonicalLift x i ∈ Icc (0 : ℝ) 1 := by
    by_cases hi : rad i
    · simpa only [canonicalLift_apply_radial x hi] using hx i hi
    · rw [canonicalLift_apply_angular x hi]
      exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  exact ⟨fun i => (h i).1, fun i => (h i).2⟩

private theorem canonicalLift_add_shift (x : X) :
    canonicalLift x + (fun i => (angularShift x i : ℝ)) = x :=
  sub_add_cancel _ _

variable (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v)

local notation "W" => schubertWords u v w

private theorem angularShift_zero (x : X) (i : Fin (IncidenceWords.size W)) :
    angularShift x ((finCongr (schubertWords_dimension u v w bal))
      (sourceIndexEquiv W (.inl i))) = 0 := by
  apply ite_eq_left
  exact (schubertSource_radial_iff u v w bal _).mp ⟨i, rfl⟩

/-- Wrap the angle coordinates of any real lift while keeping its closed-interval radii. -/
def wrapLiftedSchubertSource (x : X) (hx : ∀ i, rad i → x i ∈ Icc (0 : ℝ) 1) :
    PolarParameterSpace W :=
  wrapSchubertSource u v w bal (canonicalLift x) (canonicalLift_mem_Icc x hx)

/-- On a closed cube lift, both ways of wrapping give the same polar point. -/
theorem wrapLiftedSchubertSource_closed (x : X) (hx : x ∈ Icc 0 1) :
    wrapLiftedSchubertSource u v w bal x (fun i _ => by
      change (∀ j, (0 : ℝ) ≤ x j) ∧ (∀ j, x j ≤ 1) at hx
      exact ⟨hx.1 i, hx.2 i⟩) =
      wrapSchubertSource u v w bal x hx := by
  unfold wrapLiftedSchubertSource
  apply (wrapSchubertSource_eq_iff_seams u v w bal _ _ _ hx).mpr
  refine ⟨fun i hi => canonicalLift_apply_radial x hi, ?_⟩
  intro i hi
  rw [canonicalLift_apply_angular x (not_lt.mpr hi)]
  by_cases h : x i = 1
  · exact Or.inr (Or.inl ⟨(congrArg Int.fract h).trans Int.fract_one, h⟩)
  · exact Or.inl (Int.fract_eq_self.mpr ⟨hx.1 i, lt_of_le_of_ne (hx.2 i) h⟩)

/-- The interior test for an arbitrary lift examines only its radial coordinates. -/
theorem wrapLiftedSchubertSource_mem_interior (x : X)
    (hx : ∀ i, rad i → x i ∈ Icc (0 : ℝ) 1) :
    wrapLiftedSchubertSource u v w bal x hx ∈ polarParameterInterior W ↔
      ∀ i, rad i → x i ∈ Ioo (0 : ℝ) 1 := by
  let j (i : Fin (IncidenceWords.size W)) :=
    (finCongr (schubertWords_dimension u v w bal)) (sourceIndexEquiv W (.inl i))
  have hr (i : Fin (IncidenceWords.size W)) : rad (j i) :=
    (schubertSource_radial_iff u v w bal _).mp ⟨i, rfl⟩
  change (∀ i, canonicalLift x (j i) ∈ Ioo (0 : ℝ) 1) ↔ _
  simp only [canonicalLift_apply_radial x (hr _)]
  constructor
  · intro h k hk
    obtain ⟨i, rfl⟩ := (schubertSource_radial_iff u v w bal k).mpr hk
    exact h i
  · exact fun h i => h (j i) (hr i)

/-- Two lifts represent the same polar point exactly when their angular coordinates differ
by integers and their radial coordinates agree. -/
theorem wrapLiftedSchubertSource_eq_iff (x y : X)
    (hx : ∀ i, rad i → x i ∈ Icc (0 : ℝ) 1) (hy : ∀ i, rad i → y i ∈ Icc (0 : ℝ) 1) :
    wrapLiftedSchubertSource u v w bal x hx = wrapLiftedSchubertSource u v w bal y hy ↔
      ∃ a : Fin (coordinateDimension n) → ℤ, (∀ i, rad i → a i = 0) ∧
        x = y + fun i => (a i : ℝ) := by
  have hseams := wrapSchubertSource_eq_iff_seams u v w bal (canonicalLift x) (canonicalLift y)
    (canonicalLift_mem_Icc x hx) (canonicalLift_mem_Icc y hy)
  constructor
  · intro h
    obtain ⟨hr, ha⟩ := hseams.mp h
    have heq : canonicalLift x = canonicalLift y := by
      funext i
      by_cases hi : rad i
      · exact hr i hi
      · rcases ha i (le_of_not_gt hi) with he | ⟨_, he⟩ | ⟨he, _⟩
        · exact he
        · rw [canonicalLift_apply_angular y hi] at he
          exact ((Int.fract_lt_one _).ne he).elim
        · rw [canonicalLift_apply_angular x hi] at he
          exact ((Int.fract_lt_one _).ne he).elim
    refine ⟨fun i => angularShift x i - angularShift y i, ?_, ?_⟩
    · intro i hi
      simp [angularShift, hi]
    · funext i
      have he := congrFun heq i
      change x i - (angularShift x i : ℝ) = y i - (angularShift y i : ℝ) at he
      change x i = y i + ((angularShift x i - angularShift y i : ℤ) : ℝ)
      push_cast
      linarith
  · rintro ⟨a, ha, rfl⟩
    apply hseams.mpr
    refine ⟨?_, ?_⟩
    · intro i hi
      simp only [canonicalLift_apply_radial _ hi, Pi.add_apply, ha i hi, Int.cast_zero, add_zero]
    · intro i hi
      exact Or.inl (by
        simp only [canonicalLift_apply_angular _ (not_lt.mpr hi), Pi.add_apply,
          Int.fract_add_intCast])

private theorem schubertIncidence_canonicalLift (x : X) :
    schubertIncidence u v w bal (canonicalLift x) = schubertIncidence u v w bal x := by
  have h := schubertIncidence_add_integer_angles u v w bal (canonicalLift x) (angularShift x)
    (angularShift_zero u v w bal x)
  change schubertIncidence u v w bal (canonicalLift x + fun i => (angularShift x i : ℝ)) =
    schubertIncidence u v w bal (canonicalLift x) at h
  rw [canonicalLift_add_shift] at h
  exact h.symm

/-- Imaginary evaluation in any lift agrees with the real-coordinate formula. -/
theorem evIm_wrapLifted (x : X) (hx : ∀ i, rad i → x i ∈ Icc (0 : ℝ) 1) :
    evIm u v w (wrapLiftedSchubertSource u v w bal x hx) = schubertCoords u v w bal x := by
  rw [wrapLiftedSchubertSource, evIm_wrap]
  exact congrArg targetCoords (schubertIncidence_canonicalLift u v w bal x)

/-- The distance marker in any lift agrees with the real-coordinate formula. -/
theorem distISq_wrapLifted (x : X) (hx : ∀ i, rad i → x i ∈ Icc (0 : ℝ) 1) :
    distISq u v w (wrapLiftedSchubertSource u v w bal x hx) =
      schubertBranchMarker u v w bal x := by
  rw [wrapLiftedSchubertSource, distISq_wrap]
  unfold schubertBranchMarker
  rw [schubertIncidence_canonicalLift u v w bal x]

/-- The Euclidean derivative also agrees with its formula in any angular lift. -/
theorem evImPolarDerivative_wrapLifted (x : X) (hx : ∀ i, rad i → x i ∈ Icc (0 : ℝ) 1) :
    evImPolarDerivative u v w bal (wrapLiftedSchubertSource u v w bal x hx) =
      fderiv ℝ (schubertEuclideanCoords u v w bal) (WithLp.toLp 2 x) := by
  rw [wrapLiftedSchubertSource, evImPolarDerivative_wrap]
  have h := schubertDerivative_add_integer_angles u v w bal (canonicalLift x) (angularShift x)
    (angularShift_zero u v w bal x)
  rw [canonicalLift_add_shift] at h
  exact h.symm

/-- Every point whose value is within the excluded neighborhood radius is an interior point
with derivative least expansion above that radius. -/
theorem polarSource_regular_of_close {τ : ℝ} {t : X}
    (havoid : ¬ NearPolarExceptional u v w bal τ t) (ω : PolarParameterSpace W)
    (hclose : ‖evIm u v w ω - t‖ ≤ τ) :
    ω ∈ polarParameterInterior W ∧ ¬ NearSingular (evImPolarDerivative u v w bal ω) τ := by
  constructor
  · by_contra h
    exact havoid ⟨evIm u v w ω, Or.inl ⟨ω, h, rfl⟩, hclose⟩
  · intro h
    exact havoid ⟨evIm u v w ω, Or.inr ⟨ω, h, rfl⟩, hclose⟩

private theorem continuous_of_closed_wrap {Y : Type*} [TopologicalSpace Y]
    {g : PolarParameterSpace W → Y}
    (h : Continuous fun x : Icc (0 : X) 1 => g (wrapSchubertSource u v w bal x.val x.prop)) :
    Continuous g := by
  let R := schubertSourceReindex u v w bal
  let wrap (x : Icc (0 : X) 1) := wrapSchubertSource u v w bal x.val x.prop
  have hc (i : Fin (IncidenceWords.dimension W)) :
      Continuous (fun x : Icc (0 : X) 1 => R x.val i) :=
    (continuous_apply i).comp (R.continuous.comp continuous_subtype_val)
  have hθ (i : Fin (IncidenceWords.dimension W)) : Continuous (fun x : Icc (0 : X) 1 =>
      (R x.val i : UnitAddCircle)) :=
    (AddCircle.continuous_mk' (1 : ℝ)).comp (hc i)
  have hr (i : Fin (IncidenceWords.size W)) :
      Continuous (fun x : Icc (0 : X) 1 => (wrap x).1 i) :=
    (hc (sourceIndexEquiv W (.inl i))).subtype_mk fun x => ((wrap x).1 i).prop
  have hw : Continuous wrap := (continuous_pi hr).prodMk
    ((continuous_pi fun i : Fin (IncidenceWords.size W) =>
      hθ (sourceIndexEquiv W (.inr (.inl i)))).prodMk
      ((continuous_pi fun i : Fin n => hθ (sourceIndexEquiv W (.inr (.inr (.inl i))))).prodMk
        (continuous_pi fun i : Fin n => hθ (sourceIndexEquiv W (.inr (.inr (.inr i)))))))
  have hs : Function.Surjective wrap := fun ω =>
    ⟨⟨schubertPolarLift u v w bal ω, schubertPolarLift_mem_Icc u v w bal ω⟩,
      wrapSchubertSource_schubertPolarLift u v w bal ω⟩
  let : CompactSpace (Icc (0 : X) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact (hw.isClosedMap.isQuotientMap hw hs).continuous_iff.mpr h

include bal in
/-- Imaginary evaluation is continuous across the angular seams of the polar source. -/
theorem continuous_evIm : Continuous (evIm u v w) := by
  apply continuous_of_closed_wrap u v w bal
  simp only [evIm_wrap]
  exact (contDiff_schubertCoords 1 u v w bal).continuous.comp continuous_subtype_val

include bal in
/-- The distance marker is continuous across the angular seams of the polar source. -/
theorem continuous_distISq : Continuous (distISq u v w) := by
  apply continuous_of_closed_wrap u v w bal
  simp only [distISq_wrap]
  exact (contDiff_schubertBranchMarker 1 u v w bal).continuous.comp continuous_subtype_val

section Chart

open Encodings

attribute [local irreducible] inputDimension inputPermutation

variable (z : List Bool) (hz : ValidPermutationTriple z) (hb : inputIsBalanced z)

local notation "rank" => inputDimension z
local notation "E" => EuclideanSpace ℝ (Fin (coordinateDimension rank))
local notation "u₀" => inputPermutation 0 z hz
local notation "v₀" => inputPermutation 1 z hz
local notation "w₀" => inputPermutation 2 z hz
local notation "b₀" => Iff.mp (inputIsBalanced_iff z hz) hb

/-- The Euclidean evaluation on the source of each polar chart agrees with the smooth lift. -/
theorem evIm_conditionalPolarChart (center : E) {x : E}
    (hx : x ∈ (conditionalPolarChart z hz hb center).source) :
    WithLp.toLp 2 (evIm u₀ v₀ w₀ (conditionalPolarChart z hz hb center x)) =
      schubertEuclideanCoords u₀ v₀ w₀ b₀ x := by
  let x₀ := WithLp.ofLp x
  have hr (i : Fin (coordinateDimension rank)) (hi : i.val < rank * (rank - 1)) :
      x₀ i ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨j, rfl⟩ := (schubertSource_radial_iff u₀ v₀ w₀ b₀ i).mpr hi
    exact Ioo_subset_Icc_self (hx.1 j (mem_univ _))
  have hshift := conditionalPolarChart_add_angles z hz hb center (canonicalLift x₀)
    (angularShift x₀) (angularShift_zero u₀ v₀ w₀ b₀ x₀)
  rw [canonicalLift_add_shift, WithLp.toLp_ofLp] at hshift
  rw [hshift, conditionalPolarChart_closed z hz hb center (canonicalLift_mem_Icc x₀ hr)]
  exact congrArg (WithLp.toLp 2) (evIm_wrapLifted u₀ v₀ w₀ b₀ x₀ hr)

end Chart

end Sandwich
