import SchubertSandwich.SchubertIntersections.CellCoordinates
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Triangular dependence of positive-root matrix products

In a product of upper transvections, an entry of height `h` depends only on
parameters of height at most `h`. The contribution of the parameter in that
entry is linear; every other contribution travels through smaller heights.
These facts give increasing-root-height coordinate recovery.
-/

noncomputable section

namespace SchubertIntersections

open Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Multiply the prescribed positive-root transvections in their given word order. -/
def rootProduct (roots : List (Fin n × Fin n)) (x : (Fin n × Fin n) → R) :
    Matrix (Fin n) (Fin n) R :=
  (roots.map fun p => Matrix.transvection p.1 p.2 (x p)).prod

/-- A root product depends only on the parameters at its listed positions. -/
theorem rootProduct_congr (roots : List (Fin n × Fin n))
    (x y : (Fin n × Fin n) → R) (hxy : ∀ p ∈ roots, x p = y p) :
    rootProduct roots x = rootProduct roots y := by
  induction roots with
  | nil => rfl
  | cons p roots ih =>
    change Matrix.transvection p.1 p.2 (x p) * rootProduct roots x =
      Matrix.transvection p.1 p.2 (y p) * rootProduct roots y
    rw [hxy p List.mem_cons_self, ih (fun q hq => hxy q (List.mem_cons_of_mem p hq))]
/-- Products at positive-root positions are upper triangular. -/
theorem rootProduct_isUpperTriangular (roots : List (Fin n × Fin n))
    (x : (Fin n × Fin n) → R) (hroots : ∀ p ∈ roots, p.1 < p.2) :
    (rootProduct roots x).IsUpperTriangular := by
  induction roots with
  | nil => exact Matrix.blockTriangular_one
  | cons p roots ih =>
    have hp := hroots p (List.mem_cons_self)
    have htail : ∀ q ∈ roots, q.1 < q.2 := fun q hq => hroots q (List.mem_cons_of_mem p hq)
    change (Matrix.transvection p.1 p.2 (x p) * rootProduct roots x).IsUpperTriangular
    exact (Matrix.blockTriangular_transvection hp.le (x p)).mul (ih htail)

/-- Products at positive-root positions have diagonal entries one. -/
theorem rootProduct_diag (roots : List (Fin n × Fin n)) (x : (Fin n × Fin n) → R)
    (hroots : ∀ p ∈ roots, p.1 < p.2) (i : Fin n) : rootProduct roots x i i = 1 := by
  induction roots with
  | nil => exact Matrix.one_apply_eq i
  | cons p roots ih =>
    have hp := hroots p (List.mem_cons_self)
    have htail : ∀ q ∈ roots, q.1 < q.2 := fun q hq => hroots q (List.mem_cons_of_mem p hq)
    change (Matrix.transvection p.1 p.2 (x p) * rootProduct roots x) i i = 1
    by_cases hi : i = p.1
    · subst i
      rw [Matrix.transvection_mul_apply_same, ih htail,
        rootProduct_isUpperTriangular roots x htail hp, mul_zero, add_zero]
    · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hi]
      exact ih htail

/-- Entries below a given root height agree when all parameters below that height agree. -/
theorem rootProduct_entry_eq_of_eq_below (roots : List (Fin n × Fin n))
    (x y : (Fin n × Fin n) → R) (h : ℕ)
    (hroots : ∀ p ∈ roots, p.1 < p.2)
    (hxy : ∀ p ∈ roots, p.2.val < p.1.val + h → x p = y p)
    (i j : Fin n) (hij : j.val < i.val + h) :
    rootProduct roots x i j = rootProduct roots y i j := by
  induction roots generalizing i j with
  | nil => rfl
  | cons p roots ih =>
    have hp := hroots p (List.mem_cons_self)
    have htail : ∀ q ∈ roots, q.1 < q.2 := fun q hq => hroots q (List.mem_cons_of_mem p hq)
    have hxytail : ∀ q ∈ roots, q.2.val < q.1.val + h → x q = y q :=
      fun q hq => hxy q (List.mem_cons_of_mem p hq)
    change (Matrix.transvection p.1 p.2 (x p) * rootProduct roots x) i j =
      (Matrix.transvection p.1 p.2 (y p) * rootProduct roots y) i j
    by_cases hi : i = p.1
    · subst i
      rw [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_same,
        ih htail hxytail _ _ hij]
      by_cases hj : j < p.2
      · rw [rootProduct_isUpperTriangular roots x htail hj,
          rootProduct_isUpperTriangular roots y htail hj, mul_zero, mul_zero]
      · have hpheight : p.2.val < p.1.val + h := by
          have hjval : p.2.val ≤ j.val := le_of_not_gt hj
          omega
        have hpval := hxy p (List.mem_cons_self) hpheight
        have htailheight : j.val < p.2.val + h := by
          have hpval : p.1.val < p.2.val := hp
          omega
        rw [hpval, ih htail hxytail _ _ htailheight]
    · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hi,
        Matrix.transvection_mul_apply_of_ne _ _ _ _ hi]
      exact ih htail hxytail _ _ hij

end SchubertIntersections
