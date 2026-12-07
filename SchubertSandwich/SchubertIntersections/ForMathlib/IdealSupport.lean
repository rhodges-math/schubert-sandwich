import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

/-!
# Supports of finite intersections of ideal sheaves

Intersecting two ideal sheaves takes the union of their closed supports.
-/

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

/-- A finite intersection of ideal sheaves has the union of their closed supports. -/
theorem support_inf {X : Scheme.{u}} (I J : X.IdealSheafData) :
    (I ⊓ J).support = I.support ⊔ J.support := by
  rw [← support_radical (I ⊓ J), radical_inf, ← radical_mul,
    support_radical, support_mul]

end AlgebraicGeometry.Scheme.IdealSheafData
