import SchubertSandwich.Paper.ConditionalGeometryExceptional
import SchubertSandwich.CompactIncidence.SourceAngleSeams
import SchubertSandwich.CompactIncidence.SchubertPeriodicity

/-! # Exceptional values on the polar source

The lifted radial faces and the quotient boundary give the same image.
Angular endpoint identifications preserve the differential as well as the
map, so the threshold condition descends to the circle variables.
-/

noncomputable section

namespace Sandwich

open CompactIncidence ConditionalCounting Encodings Set Schubert.FinPermutation

variable {n : ℕ} (u v w : Equiv.Perm (Fin n)) (hbal : length w = length u + length v)

local notation "X" => (Fin (coordinateDimension n) → ℝ)
local notation "Ω" => PolarParameterSpace (schubertWords u v w)
local notation "F" => schubertCoords u v w hbal

private theorem mem_axisCube_iff (x : X) :
    x ∈ axisCube (fun _ => 0) 1 ↔ x ∈ Icc 0 1 := by
  constructor
  · intro h
    exact ⟨fun i => (h i (mem_univ i)).1,
      fun i => by simpa only [zero_add, Pi.one_apply] using (h i (mem_univ i)).2⟩
  · intro h i _
    exact ⟨h.1 i, by simpa only [zero_add, Pi.one_apply] using h.2 i⟩

/-- Radial endpoints in any representative give exactly the polar boundary. -/
theorem wrapSchubertSource_mem_boundary {x : X} (hx : x ∈ Icc 0 1) :
    wrapSchubertSource u v w hbal x hx ∉ polarParameterInterior (schubertWords u v w) ↔
      x ∈ conditionalRadialBoundary n := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Classical.not_forall.mp h
    let j := finCongr (schubertWords_dimension u v w hbal)
      (sourceIndexEquiv (schubertWords u v w) (.inl i))
    have hj := (schubertSource_radial_iff u v w hbal j).mp ⟨i, rfl⟩
    change ¬ (0 < x j ∧ x j < 1) at hi
    have hzero : 0 ≤ x j := hx.1 j
    have hone : x j ≤ 1 := hx.2 j
    refine ⟨(mem_axisCube_iff x).mpr hx, j, hj, ?_⟩
    rcases not_and_or.mp hi with h | h
    · exact Or.inl (le_antisymm (le_of_not_gt h) hzero)
    · exact Or.inr (le_antisymm hone (le_of_not_gt h))
  · rintro ⟨_, j, hj, hface⟩ hi
    obtain ⟨i, rfl⟩ := (schubertSource_radial_iff u v w hbal j).mpr hj
    have hi' := hi i
    change 0 < x _ ∧ x _ < 1 at hi'
    rcases hface with hx0 | hx1
    · exact (ne_of_gt hi'.1) hx0
    · exact (ne_of_lt hi'.2) hx1

/-- Integral shifts of the angular coordinates preserve the derivative in the
lifted Euclidean frame. -/
theorem schubertDerivative_add_integer_angles (y : X) (m : Fin (coordinateDimension n) → ℤ)
    (hm : ∀ i : Fin (schubertWords u v w).size,
      m (finCongr (schubertWords_dimension u v w hbal)
        (sourceIndexEquiv (schubertWords u v w) (.inl i))) = 0) :
    euclideanLiftDerivative F (y + fun j => (m j : ℝ)) = euclideanLiftDerivative F y := by
  have hperiod (z : X) : F (z + fun j => (m j : ℝ)) = F z :=
    congrArg targetCoords (schubertIncidence_add_integer_angles u v w hbal z m hm)
  have hshift (z : EuclideanSpace ℝ (Fin (coordinateDimension n))) :
      euclideanLift F (z + WithLp.toLp 2 (fun j => (m j : ℝ))) = euclideanLift F z :=
    congrArg (WithLp.toLp 2) (hperiod (WithLp.ofLp z))
  have he : (fun z => euclideanLift F (z + WithLp.toLp 2 (fun j => (m j : ℝ)))) = euclideanLift F :=
    funext hshift
  have heval := congrArg (fun f => fderiv ℝ f (WithLp.toLp 2 y)) he
  rw [fderiv_comp_add_right, ← WithLp.toLp_add] at heval
  exact heval

/-- The differential in the lifted radius and angle frames agrees at two
representatives of the same polar point. -/
theorem schubertDerivative_eq_of_wrap {x y : X} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1)
    (h : wrapSchubertSource u v w hbal x hx = wrapSchubertSource u v w hbal y hy) :
    euclideanLiftDerivative F x = euclideanLiftDerivative F y := by
  classical
  obtain ⟨hr, ha⟩ := (wrapSchubertSource_eq_iff_seams u v w hbal x y hx hy).mp h
  let m : Fin (coordinateDimension n) → ℤ := fun j =>
    if x j = y j then 0 else if x j = 0 then -1 else 1
  have hxy : x = y + fun j => (m j : ℝ) := by
    funext j
    change x j = y j + (m j : ℝ)
    by_cases hrad : j.val < n * (n - 1)
    · simp [m, hr j hrad]
    · rcases ha j (Nat.le_of_not_gt hrad) with he | ⟨h0, h1⟩ | ⟨h1, h0⟩
      · simp [m, he]
      · simp [m, h0, h1]
      · simp [m, h0, h1]
  have hm (i : Fin (schubertWords u v w).size) : m (finCongr (schubertWords_dimension u v w hbal)
      (sourceIndexEquiv (schubertWords u v w) (.inl i))) = 0 := by
    let j := finCongr (schubertWords_dimension u v w hbal)
      (sourceIndexEquiv (schubertWords u v w) (.inl i))
    exact ite_eq_left (hr j ((schubertSource_radial_iff u v w hbal j).mp ⟨i, rfl⟩))
  exact hxy.symm ▸ schubertDerivative_add_integer_angles u v w hbal y m hm

/-- The derivative of imaginary evaluation in the polar radius and angle frame. -/
def evImPolarDerivative (ω : Ω) :
    EuclideanSpace ℝ (Fin (coordinateDimension n)) →L[ℝ]
      EuclideanSpace ℝ (Fin (coordinateDimension n)) :=
  euclideanLiftDerivative F (schubertPolarLift u v w hbal ω)

/-- Every lifted representative computes the same differential at the polar point. -/
theorem evImPolarDerivative_wrap {x : X} (hx : x ∈ Icc 0 1) :
    evImPolarDerivative u v w hbal (wrapSchubertSource u v w hbal x hx) =
      euclideanLiftDerivative F x := by
  apply schubertDerivative_eq_of_wrap
    u v w hbal (schubertPolarLift_mem_Icc u v w hbal _) hx
  exact wrapSchubertSource_schubertPolarLift u v w hbal _

/-- The exceptional set is the union of the boundary and near-singular
images under imaginary evaluation on the polar source. -/
theorem conditionalExceptionalValues_spec (z : List Bool) (hz : ValidPermutationTriple z)
    (hb : inputIsBalanced z) (τ : ℝ) :
    let u := inputPermutation 0 z hz
    let v := inputPermutation 1 z hz
    let w := inputPermutation 2 z hz
    let hbal := (inputIsBalanced_iff z hz).mp hb
    conditionalExceptionalValues z hz hb τ =
      evIm u v w '' (polarParameterInterior (schubertWords u v w))ᶜ ∪
      evIm u v w '' {ω | NearSingular (evImPolarDerivative u v w hbal ω) τ} := by
  dsimp only
  let u := inputPermutation 0 z hz
  let v := inputPermutation 1 z hz
  let w := inputPermutation 2 z hz
  let hbal := (inputIsBalanced_iff z hz).mp hb
  let f := schubertCoords u v w hbal
  apply congrArg₂ (· ∪ ·)
  · change f '' conditionalRadialBoundary (inputDimension z) = _
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxc := (mem_axisCube_iff x).mp hx.1
      exact ⟨wrapSchubertSource u v w hbal x hxc,
        (wrapSchubertSource_mem_boundary u v w hbal hxc).mpr hx, evIm_wrap u v w hbal x hxc⟩
    · rintro ⟨ω, hω, rfl⟩
      let x := schubertPolarLift u v w hbal ω
      have hx := schubertPolarLift_mem_Icc u v w hbal ω
      have hw := wrapSchubertSource_schubertPolarLift u v w hbal ω
      change ω ∉ polarParameterInterior (schubertWords u v w) at hω
      exact ⟨x, (wrapSchubertSource_mem_boundary u v w hbal hx).mp (by rwa [hw]),
        (evIm_wrap u v w hbal x hx).symm.trans (congrArg (evIm u v w) hw)⟩
  · change f '' {x ∈ axisCube (fun _ => 0) 1 | NearSingular (euclideanLiftDerivative f x) τ} = _
    ext t
    constructor
    · rintro ⟨x, ⟨hx, hs⟩, rfl⟩
      have hxc := (mem_axisCube_iff x).mp hx
      refine ⟨wrapSchubertSource u v w hbal x hxc, ?_, evIm_wrap u v w hbal x hxc⟩
      change NearSingular (evImPolarDerivative u v w hbal (wrapSchubertSource u v w hbal x hxc)) τ
      rw [evImPolarDerivative_wrap]
      exact hs
    · rintro ⟨ω, hω, rfl⟩
      let x := schubertPolarLift u v w hbal ω
      have hx := schubertPolarLift_mem_Icc u v w hbal ω
      have hw := wrapSchubertSource_schubertPolarLift u v w hbal ω
      exact ⟨x, ⟨(mem_axisCube_iff x).mpr hx, hω⟩,
        (evIm_wrap u v w hbal x hx).symm.trans (congrArg (evIm u v w) hw)⟩

end Sandwich
