import SchubertSandwich.SchubertIntersections.RootProducts
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Recovery of positive-root product coordinates

At height `h`, changing parameters of that height changes the corresponding
product entry by precisely the parameter difference. All other contributions
have already been determined at smaller heights. Iterating this identity
recovers arbitrary prescribed entries at all root positions.
-/

noncomputable section

namespace SchubertIntersections

open Matrix
open scoped Classical

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The change at one height is the sum of the direct root-coordinate changes. -/
theorem rootProduct_entry_sub_eq_sum_of_eq_below (roots : List (Fin n × Fin n))
    (x y : (Fin n × Fin n) → R) (h : ℕ)
    (hroots : ∀ p ∈ roots, p.1 < p.2)
    (hxy : ∀ p ∈ roots, p.2.val < p.1.val + h → x p = y p)
    (i j : Fin n) (hij : j.val = i.val + h) :
    rootProduct roots x i j - rootProduct roots y i j =
      (roots.map fun p => if p = (i, j) then x p - y p else 0).sum := by
  induction roots generalizing i j with
  | nil => simp only [rootProduct, List.map_nil, List.prod_nil, sub_self, List.sum_nil]
  | cons p roots ih =>
    have hp := hroots p List.mem_cons_self
    have htail : ∀ q ∈ roots, q.1 < q.2 := fun q hq => hroots q (List.mem_cons_of_mem p hq)
    have hxytail : ∀ q ∈ roots, q.2.val < q.1.val + h → x q = y q :=
      fun q hq => hxy q (List.mem_cons_of_mem p hq)
    have hih := ih htail hxytail i j hij
    change (Matrix.transvection p.1 p.2 (x p) * rootProduct roots x) i j -
        (Matrix.transvection p.1 p.2 (y p) * rootProduct roots y) i j =
      (if p = (i, j) then x p - y p else 0) +
        (roots.map fun q => if q = (i, j) then x q - y q else 0).sum
    by_cases hi : i = p.1
    · subst i
      rw [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_same]
      by_cases hj : p.2 = j
      · subst j
        rw [rootProduct_diag roots x htail, rootProduct_diag roots y htail]
        have heq : p = (p.1, p.2) := rfl
        rw [ite_eq_left heq, ← hih]
        ring
      · have hne : p ≠ (p.1, j) := fun heq => hj (congrArg Prod.snd heq)
        rw [ite_eq_right hne, zero_add, ← hih]
        by_cases hjlt : j < p.2
        · rw [rootProduct_isUpperTriangular roots x htail hjlt,
            rootProduct_isUpperTriangular roots y htail hjlt]
          ring
        · have hpheight : p.2.val < p.1.val + h := by
            have hjval : p.2 < j := lt_of_le_of_ne (le_of_not_gt hjlt) hj
            omega
          have hpval := hxy p List.mem_cons_self hpheight
          have htailheight : j.val < p.2.val + h := by
            have hpval : p.1.val < p.2.val := hp
            omega
          rw [hpval, rootProduct_entry_eq_of_eq_below roots x y h htail hxytail
            p.2 j htailheight]
          ring
    · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hi,
        Matrix.transvection_mul_apply_of_ne _ _ _ _ hi]
      have hne : p ≠ (i, j) := fun heq => hi (congrArg Prod.fst heq).symm
      rw [ite_eq_right hne, zero_add]
      exact hih

/-- A root occurring once changes its product entry by exactly its own coordinate change. -/
theorem rootProduct_entry_sub_eq_coordinate_sub (roots : List (Fin n × Fin n))
    (x y : (Fin n × Fin n) → R) (h : ℕ)
    (hroots : ∀ p ∈ roots, p.1 < p.2) (hnodup : roots.Nodup)
    (hxy : ∀ p ∈ roots, p.2.val < p.1.val + h → x p = y p)
    (i j : Fin n) (hij : j.val = i.val + h) (hmem : (i, j) ∈ roots) :
    rootProduct roots x i j - rootProduct roots y i j = x (i, j) - y (i, j) := by
  rw [rootProduct_entry_sub_eq_sum_of_eq_below roots x y h hroots hxy i j hij,
    ← List.sum_toFinset _ hnodup]
  simp [hmem]

end SchubertIntersections
