import SchubertSandwich.CompactIncidence.EvaluationCoordinates
import SchubertSandwich.Paper.InputWordData
import SchubertSandwich.Paper.Parameters
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Order.ProjIcc

/-! # Local Euclidean coordinates across the angular seams -/

noncomputable section

namespace Sandwich

open Set CompactIncidence Encodings
open scoped Classical

attribute [local irreducible] inputDimension inputPermutation

private theorem zero_le_one_real : (0 : ℝ) ≤ 1 := zero_le_one

/-- The radial chart uses the interior of the unit interval. -/
def conditionalRadiusChart : OpenPartialHomeomorph ℝ (Icc (0 : ℝ) 1) where
  toFun := projIcc 0 1 zero_le_one_real
  invFun := Subtype.val
  source := Ioo 0 1
  target := Subtype.val ⁻¹' Ioo 0 1
  map_source' := by
    intro x hx
    change (projIcc 0 1 zero_le_one_real x : ℝ) ∈ Ioo 0 1
    rwa [projIcc_of_mem zero_le_one_real (Ioo_subset_Icc_self hx)]
  map_target' := fun _ h => h
  left_inv' := by
    intro x hx
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one_real (Ioo_subset_Icc_self hx))
  right_inv' := fun x _ => projIcc_val zero_le_one_real x
  open_source := isOpen_Ioo
  open_target := isOpen_Ioo.preimage continuous_subtype_val
  continuousOn_toFun := continuous_projIcc.continuousOn
  continuousOn_invFun := continuous_subtype_val.continuousOn

/-- A one-turn angular chart is centered at a chosen real representative. -/
def conditionalAngleChart (a : ℝ) : OpenPartialHomeomorph ℝ UnitAddCircle :=
  AddCircle.openPartialHomeomorphCoe (1 : ℝ) (a - 1 / 2)

private theorem conditionalAngleChart_mem (a : ℝ) : a ∈ (conditionalAngleChart a).source := by
  change a ∈ Ioo (a - 1 / 2) (a - 1 / 2 + 1)
  exact ⟨by linarith, by linarith⟩

variable (z : List Bool) (hz : ValidPermutationTriple z) (hb : inputIsBalanced z)

local notation "n" => inputDimension z
local notation "d" => coordinateDimension n
local notation "X" => (Fin d → ℝ)
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "u" => inputPermutation 0 z hz
local notation "v" => inputPermutation 1 z hz
local notation "w" => inputPermutation 2 z hz
local notation "bal" => Iff.mp (inputIsBalanced_iff z hz) hb
local notation "W" => schubertWords u v w
local notation "Ω" => PolarParameterSpace W
local notation "R" => schubertSourceReindex u v w bal
local notation "s" => IncidenceWords.size (schubertWords u v w)

/-- Source reindexing followed by the four product coordinate blocks. -/
def conditionalPackedSource : E ≃ₜ
    (Fin s → ℝ) × (Fin s → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) :=
  let a := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toHomeomorph.trans
    (R).toContinuousLinearEquiv.toHomeomorph
  let b : (Fin (IncidenceWords.dimension W) → ℝ) ≃ₜ
      ((Fin s ⊕ (Fin s ⊕ (Fin n ⊕ Fin n))) → ℝ) :=
    { toFun := fun x i => x (sourceIndexEquiv W i)
      invFun := fun x i => x ((sourceIndexEquiv W).symm i)
      left_inv := by intro x; funext i; simp
      right_inv := by intro x; funext i; simp
      continuous_toFun := continuous_pi fun i => continuous_apply _
      continuous_invFun := continuous_pi fun i => continuous_apply _ }
  let c := Homeomorph.sumPiEquivProdPi (Fin s) (Fin s ⊕ (Fin n ⊕ Fin n)) (fun _ => ℝ)
  let e := Homeomorph.sumPiEquivProdPi (Fin s) (Fin n ⊕ Fin n) (fun _ => ℝ)
  let f := Homeomorph.sumPiEquivProdPi (Fin n) (Fin n) (fun _ => ℝ)
  a.trans (b.trans (c.trans ((Homeomorph.refl _).prodCongr
    (e.trans ((Homeomorph.refl _).prodCongr f)))))

/-- Local lifted coordinates use the fixed radial open interval and one chart per angle. -/
def conditionalPolarChart (center : E) : OpenPartialHomeomorph E Ω :=
  let P := conditionalPackedSource z hz hb
  let c := P center
  P.transOpenPartialHomeomorph
    ((OpenPartialHomeomorph.pi fun _ : Fin s => conditionalRadiusChart).prod
      ((OpenPartialHomeomorph.pi fun i : Fin s => conditionalAngleChart (c.2.1 i)).prod
        ((OpenPartialHomeomorph.pi fun i : Fin n => conditionalAngleChart (c.2.2.1 i)).prod
          (OpenPartialHomeomorph.pi fun i : Fin n => conditionalAngleChart (c.2.2.2 i)))))

/-- Each point with every radius in the interior is covered by its local chart. -/
theorem conditionalPolarChart_mem_source {center : E}
    (h : ∀ i : Fin s, (R (WithLp.ofLp center)) (sourceIndexEquiv W (.inl i)) ∈ Ioo (0 : ℝ) 1) :
    center ∈ (conditionalPolarChart z hz hb center).source := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i _
    exact h i
  · intro i _
    exact conditionalAngleChart_mem _
  · intro i _
    exact conditionalAngleChart_mem _
  · intro i _
    exact conditionalAngleChart_mem _

/-- On a closed cube lift, the chart map agrees with wrapping into the polar space. -/
theorem conditionalPolarChart_closed (center : E) {x : X} (hx : x ∈ Icc 0 1) :
    conditionalPolarChart z hz hb center (WithLp.toLp 2 x) = wrapSchubertSource u v w bal x hx := by
  let A := (conditionalPackedSource z hz hb) (WithLp.toLp 2 x)
  have hA : A = (fun i => R x (sourceIndexEquiv W (.inl i)),
      fun i => R x (sourceIndexEquiv W (.inr (.inl i))),
      fun i => R x (sourceIndexEquiv W (.inr (.inr (.inl i)))),
      fun i => R x (sourceIndexEquiv W (.inr (.inr (.inr i))))) := rfl
  change (fun i => projIcc 0 1 zero_le_one_real (A.1 i),
    fun i => (A.2.1 i : UnitAddCircle), fun i => (A.2.2.1 i : UnitAddCircle),
    fun i => (A.2.2.2 i : UnitAddCircle)) = _
  rw [hA]
  apply Prod.ext
  · funext i
    apply Subtype.ext
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one_real
      ((coordinateReindex_mem_Icc (finCongr (schubertWords_dimension u v w bal)) x).mpr hx |>
        fun h => ⟨h.1 _, h.2 _⟩))
  · rfl

private theorem unitCircle_add_int (x : ℝ) (a : ℤ) :
    ((x + (a : ℝ) : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  rw [AddCircle.coe_add]
  have he : ((a : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
    ⟨a, by rw [zsmul_eq_mul, mul_one]⟩
  rw [he, add_zero]

/-- The chart map uses the same polar point after any integer angular shift. -/
theorem conditionalPolarChart_add_angles (center : E) (x : X) (a : Fin d → ℤ)
    (ha : ∀ i : Fin s, a ((finCongr (schubertWords_dimension u v w bal))
      (sourceIndexEquiv W (.inl i))) = 0) :
    conditionalPolarChart z hz hb center (WithLp.toLp 2 (x + fun i => (a i : ℝ))) =
      conditionalPolarChart z hz hb center (WithLp.toLp 2 x) := by
  let r := finCongr (schubertWords_dimension u v w bal)
  have hR (i : Fin (IncidenceWords.dimension W)) : R (x + fun i => (a i : ℝ)) i =
    R x i + (a (r i) : ℝ) := by
    rw [schubertSourceReindex_apply, schubertSourceReindex_apply]
    rfl
  have hev (y : X) : conditionalPolarChart z hz hb center (WithLp.toLp 2 y) =
      (fun i => projIcc 0 1 zero_le_one_real (R y (sourceIndexEquiv W (.inl i))),
        fun i => (R y (sourceIndexEquiv W (.inr (.inl i))) : UnitAddCircle),
        fun i => (R y (sourceIndexEquiv W (.inr (.inr (.inl i)))) : UnitAddCircle),
        fun i => (R y (sourceIndexEquiv W (.inr (.inr (.inr i)))) : UnitAddCircle)) := rfl
  rw [hev, hev]
  apply Prod.ext
  · funext i
    dsimp only
    rw [hR, ha i, Int.cast_zero, add_zero]
  · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext i <;> dsimp only <;>
      rw [hR, unitCircle_add_int]

end Sandwich
