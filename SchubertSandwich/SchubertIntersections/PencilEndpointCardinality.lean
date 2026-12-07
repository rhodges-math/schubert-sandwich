import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import SchubertSandwich.SchubertIntersections.FiberCardinality
import SchubertSandwich.SchubertIntersections.ForMathlib.TargetRestriction
import SchubertSandwich.SchubertIntersections.PluckerPencilProper

/-! # Conservation of the finite count in reciprocal pencil charts -/

namespace SchubertIntersections

open FlagVarieties Topology

private def restrictedFiberEquiv {X : Type*} (p : X → ℂ) (U : Set ℂ) (z : U) :
    (U.restrictPreimage p ⁻¹' {z}) ≃ (p ⁻¹' {(z : ℂ)}) where
  toFun x := ⟨x.val.val, congrArg Subtype.val (show U.restrictPreimage p x.val = z from x.prop)⟩
  invFun x := by
    have hx : p x.val = (z : ℂ) := x.prop
    have hU : p x.val ∈ U := by
      rw [hx]
      exact z.prop
    exact ⟨⟨x.val, hU⟩, Subtype.ext hx⟩
  left_inv x := Subtype.ext (Subtype.ext rfl)
  right_inv x := Subtype.ext rfl

private theorem fiber_card_eq_on_compl {X : Type*} [TopologicalSpace X] [T2Space X]
    (p : X → ℂ) (hp : IsProperMap p) {bad : Set ℂ} (hfinite : bad.Finite)
    (hloc : IsLocalHomeomorphOn p (p ⁻¹' badᶜ)) {z w : ℂ}
    (hz : z ∉ bad) (hw : w ∉ bad) : Nat.card (p ⁻¹' {z}) = Nat.card (p ⁻¹' {w}) := by
  let U := badᶜ
  have hconn : IsPathConnected U :=
    hfinite.countable.isPathConnected_compl_of_one_lt_rank (by
      rw [Complex.rank_real_complex]
      exact Nat.one_lt_ofNat)
  let : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp hconn
  have hcover := proper_isCoveringMap (hp.restrictPreimage U) hloc.restrictPreimage
  let z' : U := ⟨z, hz⟩
  let w' : U := ⟨w, hw⟩
  have hcard := (covering_fiber_card_locally_constant hcover).apply_eq_of_preconnectedSpace z' w'
  exact (Nat.card_congr (restrictedFiberEquiv p U z')).symm.trans
    (hcard.trans (Nat.card_congr (restrictedFiberEquiv p U w')))

/-- Proper reciprocal charts with finitely many exceptional values have equal counts at zero
if zero is regular in each chart and the reciprocal nonzero fibers have equal counts. -/
theorem reciprocal_pencil_endpoint_card {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    (p : X → ℂ) (q : Y → ℂ) (hp : IsProperMap p) (hq : IsProperMap q)
    {badP badQ : Set ℂ} (hP : badP.Finite) (hQ : badQ.Finite)
    (hP₀ : 0 ∉ badP) (hQ₀ : 0 ∉ badQ)
    (hPlocal : IsLocalHomeomorphOn p (p ⁻¹' badPᶜ))
    (hQlocal : IsLocalHomeomorphOn q (q ⁻¹' badQᶜ))
    (hrecip : ∀ t : ℂ, t ≠ 0 → Nat.card (p ⁻¹' {t}) = Nat.card (q ⁻¹' {t⁻¹})) :
    Nat.card (p ⁻¹' {(0 : ℂ)}) = Nat.card (q ⁻¹' {(0 : ℂ)}) := by
  let excluded : Set ℂ := badP ∪ ((fun t : ℂ => t⁻¹) '' badQ) ∪ {0}
  have hfin : excluded.Finite := (hP.union (hQ.image _)).union (Set.finite_singleton 0)
  obtain ⟨t, ht⟩ := hfin.exists_notMem
  have htP : t ∉ badP := fun hx => ht (Or.inl (Or.inl hx))
  have htQ : t⁻¹ ∉ badQ := fun hx => ht (Or.inl (Or.inr ⟨t⁻¹, hx, inv_inv t⟩))
  have ht₀ : t ≠ 0 := fun hx => ht (Or.inr hx)
  exact (fiber_card_eq_on_compl p hp hP hPlocal hP₀ htP).trans
    ((hrecip t ht₀).trans (fiber_card_eq_on_compl q hq hQ hQlocal htQ hQ₀))

/-- A scalar projection fiber has the cardinality of the corresponding flag locus. -/
theorem card_pluckerPencil_fiber {n : ℕ} (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (A B : Matrix (Fin n) (Fin n) ℂ) (S : Set (CoordinateFlag ℂ n)) (t : ℂ) :
    Nat.card (pluckerPencilProjection a b cut A B S ⁻¹' {t}) =
      Nat.card ↥(S ∩ pluckerPencilSet a b cut A B t) := by
  apply Nat.card_congr
  refine
    { toFun := fun x => ?_
      invFun := fun x => ⟨⟨(x.val, t), x.prop⟩, rfl⟩
      left_inv := ?_
      right_inv := ?_ }
  · have ht : x.val.val.2 = t := x.prop
    have hmem := Eq.mp (congrArg (fun s => x.val.val.1 ∈ pluckerPencilSet a b cut A B s) ht)
      x.val.prop.2
    exact ⟨x.val.val.1, x.val.prop.1, hmem⟩
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (show x.val.val.2 = t from x.prop).symm
  · intro x
    exact Subtype.ext rfl

end SchubertIntersections
