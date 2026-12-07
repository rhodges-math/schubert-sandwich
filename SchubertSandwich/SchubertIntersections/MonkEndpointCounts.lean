import Mathlib.Data.Set.Card.Arithmetic
import SchubertSandwich.SchubertIntersections.MonkEndpointParameters

/-! # Disjoint Schubert intersections at the two pencil endpoints -/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Schubert.FinPermutation
open scoped BigOperators Classical Function

/-- Flags in a component obtained by applying a crossing cover to the second index. -/
def monkSecondEndpoint {n : ℕ} (cut : Fin (n - 1)) (u v w : Equiv.Perm (Fin n))
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Set (CoordinateFlag ℂ n) :=
  ⋃ y : {y // MonkCover cut v y},
    schubertIntersectionSet (u.trans Fin.revPerm) (y.val.trans Fin.revPerm) w gh

/-- Flags in a component obtained by taking a crossing predecessor of the third index. -/
def monkThirdEndpoint {n : ℕ} (cut : Fin (n - 1)) (u v w : Equiv.Perm (Fin n))
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Set (CoordinateFlag ℂ n) :=
  ⋃ z : {z // MonkCover cut z w},
    schubertIntersectionSet (u.trans Fin.revPerm) (v.trans Fin.revPerm) z.val gh

private theorem schubertIntersection_mem_open {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    {hb : length u + length v + length w = 2 * length (Fin.revPerm : Equiv.Perm (Fin n))}
    {gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ}
    (hgood : gh ∉ exceptionalParameters u v w hb) {P : CoordinateFlag ℂ n}
    (hP : P ∈ schubertIntersectionSet u v w gh) : (P, gh) ∈ openCellIncidence u v w :=
  mem_openCellIncidence_of_not_boundary u v w hP
    (fun h => hgood ((mem_exceptionalParameters_iff u v w hb gh).mpr (Or.inl h)))

private theorem card_coverUnion {α ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (S : ι → Set α) (hfinite : ∀ i : Subtype p, (S i.val).Finite)
    (hdisjoint : Pairwise (Disjoint on (fun i : Subtype p => S i.val))) :
    Nat.card (⋃ i : Subtype p, S i.val) = ∑ i, if p i then Nat.card (S i) else 0 := by
  simp_rw [Nat.card_coe_set_eq]
  rw [Set.ncard_iUnion_of_finite hfinite hdisjoint, finsum_eq_sum_of_fintype, ← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun i => by simp) (fun i => (S i).ncard)).symm

/-- The second endpoint is finite, and the distinct cover components give the left cut sum. -/
theorem monkSecondEndpoint_count {n : ℕ} {cut : Fin (n - 1)}
    {u v w : Equiv.Perm (Fin n)} {hdegree : length w = length u + length v + 1}
    {gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ}
    (hgood : monkEndpointGood cut u v w hdegree gh) :
    (monkSecondEndpoint cut u v w gh).Finite ∧
    Nat.card (monkSecondEndpoint cut u v w gh) =
      ∑ y : Equiv.Perm (Fin n), if MonkCover cut v y then schubertCoefficient u y w else 0 := by
  let S (y : Equiv.Perm (Fin n)) :=
    schubertIntersectionSet (u.trans Fin.revPerm) (y.trans Fin.revPerm) w gh
  have hfinite (y : {y // MonkCover cut v y}) : (S y.val).Finite :=
    schubertIntersectionSet.finite_on_good _ _ _ _ gh (hgood.1 y.val y.prop)
  refine ⟨Set.finite_iUnion hfinite, ?_⟩
  unfold monkSecondEndpoint
  rw [card_coverUnion (MonkCover cut v) S hfinite]
  · apply Finset.sum_congr rfl
    intro y _
    by_cases hy : MonkCover cut v y
    · simp only [ite_eq_left hy]
      exact schubertIntersectionSet.card_coefficient u y w
        (monkSecond_balanced hdegree hy) gh (hgood.1 y hy)
    · simp only [ite_eq_right hy]
  · intro a b hab
    apply Set.disjoint_left.mpr
    intro P ha hb
    obtain ⟨x, hx⟩ := (schubertIntersection_mem_open (hgood.1 a.val a.prop) ha).2.1
    obtain ⟨y, hy⟩ := (schubertIntersection_mem_open (hgood.1 b.val b.prop) hb).2.1
    have heq := eq_of_cellFlag_eq (hx.trans hy.symm)
    apply hab
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact Fin.revPerm.injective (congrArg (fun e : Equiv.Perm (Fin n) => e i) heq)

/-- The third endpoint is finite, and the distinct predecessor components give the right cut sum. -/
theorem monkThirdEndpoint_count {n : ℕ} {cut : Fin (n - 1)}
    {u v w : Equiv.Perm (Fin n)} {hdegree : length w = length u + length v + 1}
    {gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ}
    (hgood : monkEndpointGood cut u v w hdegree gh) :
    (monkThirdEndpoint cut u v w gh).Finite ∧
    Nat.card (monkThirdEndpoint cut u v w gh) =
      ∑ z : Equiv.Perm (Fin n), if MonkCover cut z w then schubertCoefficient u v z else 0 := by
  let S (z : Equiv.Perm (Fin n)) :=
    schubertIntersectionSet (u.trans Fin.revPerm) (v.trans Fin.revPerm) z gh
  have hfinite (z : {z // MonkCover cut z w}) : (S z.val).Finite :=
    schubertIntersectionSet.finite_on_good _ _ _ _ gh (hgood.2 z.val z.prop)
  refine ⟨Set.finite_iUnion hfinite, ?_⟩
  unfold monkThirdEndpoint
  rw [card_coverUnion (fun z => MonkCover cut z w) S hfinite]
  · apply Finset.sum_congr rfl
    intro z _
    by_cases hz : MonkCover cut z w
    · simp only [ite_eq_left hz]
      exact schubertIntersectionSet.card_coefficient u v z
        (monkThird_balanced hdegree hz) gh (hgood.2 z hz)
    · simp only [ite_eq_right hz]
  · intro a b hab
    apply Set.disjoint_left.mpr
    intro P ha hb
    obtain ⟨x, hx⟩ := (schubertIntersection_mem_open (hgood.2 a.val a.prop) ha).2.2
    obtain ⟨y, hy⟩ := (schubertIntersection_mem_open (hgood.2 b.val b.prop) hb).2.2
    exact hab (Subtype.ext (eq_of_cellFlag_eq (hx.trans hy.symm)))

/-- The second endpoint in the reciprocal chart is the third endpoint in the original chart. -/
theorem monkSecondEndpoint_reverse {n : ℕ} (cut : Fin (n - 1)) (u v w : Equiv.Perm (Fin n))
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    monkSecondEndpoint cut u (w.trans Fin.revPerm) (v.trans Fin.revPerm) (gh.2, gh.1) =
      monkThirdEndpoint cut u v w gh := by
  have hrev (a : Equiv.Perm (Fin n)) : (a.trans Fin.revPerm).trans Fin.revPerm = a := by
    apply Equiv.ext
    intro i
    exact Fin.rev_rev (a i)
  ext P
  simp only [monkSecondEndpoint, monkThirdEndpoint, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨y, hy⟩, hP⟩
    have hcover : MonkCover cut (y.trans Fin.revPerm) w := by
      simpa only [hrev] using hy.reverse
    exact ⟨⟨y.trans Fin.revPerm, hcover⟩, hP.1, hP.2.2, hP.2.1⟩
  · rintro ⟨⟨z, hz⟩, hP⟩
    refine ⟨⟨z.trans Fin.revPerm, hz.reverse⟩, ?_⟩
    change P ∈ schubertIntersectionSet (u.trans Fin.revPerm)
      ((z.trans Fin.revPerm).trans Fin.revPerm) (v.trans Fin.revPerm) (gh.2, gh.1)
    rw [hrev]
    exact ⟨hP.1, hP.2.2, hP.2.1⟩

end SchubertIntersections
