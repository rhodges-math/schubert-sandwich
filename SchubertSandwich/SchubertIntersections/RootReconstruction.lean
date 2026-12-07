import SchubertSandwich.SchubertIntersections.RootRecovery

/-!
# Increasing-height recovery of root-product parameters

Start with zero parameters. At height `h`, correct each root coordinate by the
difference between the desired matrix entry and the current product entry.
The same-height difference identity proves all earlier heights remain fixed
and every new entry is correct. No order assumption on the distinct positive
root list is needed for this recovery.
-/

noncomputable section

namespace SchubertIntersections

open scoped Classical

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Recover root parameters by correcting successively increasing matrix-entry heights. -/
def rootRecovery (roots : List (Fin n × Fin n)) (M : Matrix (Fin n) (Fin n) R) :
    ℕ → (Fin n × Fin n) → R
  | 0 => fun _ => 0
  | h + 1 => fun p =>
      if p.2.val = p.1.val + (h + 1) then
        rootRecovery roots M h p + M p.1 p.2 - rootProduct roots (rootRecovery roots M h) p.1 p.2
      else rootRecovery roots M h p

/-- One recovery stage changes exactly its prescribed height. -/
theorem rootRecovery_succ_apply (roots : List (Fin n × Fin n))
    (M : Matrix (Fin n) (Fin n) R) (h : ℕ) (p : Fin n × Fin n) :
    rootRecovery roots M (h + 1) p =
      if p.2.val = p.1.val + (h + 1) then
        rootRecovery roots M h p + M p.1 p.2 - rootProduct roots (rootRecovery roots M h) p.1 p.2
      else rootRecovery roots M h p := rfl
/-- Correcting height `h+1` does not change parameters at smaller heights. -/
theorem rootRecovery_succ_eq_below (roots : List (Fin n × Fin n))
    (M : Matrix (Fin n) (Fin n) R) (h : ℕ) (p : Fin n × Fin n)
    (hp : p.2.val < p.1.val + (h + 1)) :
    rootRecovery roots M (h + 1) p = rootRecovery roots M h p := by
  rw [rootRecovery_succ_apply, ite_eq_right (by omega)]

/-- After height `h`, the product has every prescribed root entry of height at most `h`. -/
theorem rootRecovery_matches (roots : List (Fin n × Fin n))
    (M : Matrix (Fin n) (Fin n) R) (hroots : ∀ p ∈ roots, p.1 < p.2)
    (hnodup : roots.Nodup) (h : ℕ) :
    ∀ p ∈ roots, p.2.val ≤ p.1.val + h →
      rootProduct roots (rootRecovery roots M h) p.1 p.2 = M p.1 p.2 := by
  induction h with
  | zero =>
    intro p hp hheight
    have hpositive : p.1.val < p.2.val := hroots p hp
    omega
  | succ h ih =>
    intro p hp hheight
    have hxy : ∀ q ∈ roots, q.2.val < q.1.val + (h + 1) →
        rootRecovery roots M (h + 1) q = rootRecovery roots M h q :=
      fun q _ hq => rootRecovery_succ_eq_below roots M h q hq
    by_cases heq : p.2.val = p.1.val + (h + 1)
    · have hd := rootProduct_entry_sub_eq_coordinate_sub roots
        (rootRecovery roots M (h + 1)) (rootRecovery roots M h) (h + 1)
        hroots hnodup hxy p.1 p.2 heq hp
      have hcoord : rootRecovery roots M (h + 1) p - rootRecovery roots M h p =
          M p.1 p.2 - rootProduct roots (rootRecovery roots M h) p.1 p.2 := by
        rw [rootRecovery_succ_apply, ite_eq_left heq]
        ring
      rw [hcoord] at hd
      have hcancel := congrArg
        (fun z : R => z + rootProduct roots (rootRecovery roots M h) p.1 p.2) hd
      simpa only [sub_add_cancel] using hcancel
    · have hsmaller : p.2.val ≤ p.1.val + h := by omega
      have hbelow : p.2.val < p.1.val + (h + 1) := by omega
      exact (rootProduct_entry_eq_of_eq_below roots
        (rootRecovery roots M (h + 1)) (rootRecovery roots M h) (h + 1)
        hroots hxy p.1 p.2 hbelow).trans (ih p hp hsmaller)

/-- Matrix size bounds every positive-root height, so finitely many stages
recover all root entries. -/
theorem rootRecovery_matches_all (roots : List (Fin n × Fin n))
    (M : Matrix (Fin n) (Fin n) R) (hroots : ∀ p ∈ roots, p.1 < p.2)
    (hnodup : roots.Nodup) (p : Fin n × Fin n) (hp : p ∈ roots) :
    rootProduct roots (rootRecovery roots M n) p.1 p.2 = M p.1 p.2 := by
  apply rootRecovery_matches roots M hroots hnodup n p hp
  have hbound := p.2.isLt
  omega

/-- Equal positive-root products have equal coordinates at every listed root. -/
theorem rootProduct_coordinates_eq (roots : List (Fin n × Fin n))
    (x y : (Fin n × Fin n) → R) (hroots : ∀ p ∈ roots, p.1 < p.2)
    (hnodup : roots.Nodup) (hproduct : rootProduct roots x = rootProduct roots y) :
    ∀ p ∈ roots, x p = y p := by
  have hthrough : ∀ h : ℕ, ∀ p ∈ roots, p.2.val ≤ p.1.val + h → x p = y p := by
    intro h
    induction h with
    | zero =>
      intro p hp hheight
      have hpositive : p.1.val < p.2.val := hroots p hp
      omega
    | succ h ih =>
      intro p hp hheight
      by_cases heq : p.2.val = p.1.val + (h + 1)
      · have hxy : ∀ q ∈ roots, q.2.val < q.1.val + (h + 1) → x q = y q := by
          intro q hq hqheight
          exact ih q hq (by omega)
        have hd := rootProduct_entry_sub_eq_coordinate_sub roots x y (h + 1)
          hroots hnodup hxy p.1 p.2 heq hp
        rw [hproduct, sub_self] at hd
        exact sub_eq_zero.mp hd.symm
      · exact ih p hp (by omega)
  intro p hp
  apply hthrough n p hp
  have hbound := p.2.isLt
  omega

end SchubertIntersections
