import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmQuery
import SchubertSandwich.PolynomialSystems.Roadmaps.GermPolynomialSigns
import Mathlib.Data.Finset.Max

/-! # Endpoints and left limits of univariate polynomial sign sets -/
namespace PolynomialSystems

open Polynomial Set

variable {K : Type*} [Field K] [LinearOrder K]

private theorem gt_zero_iff_sign {a : K} :
    orderedEvaluationSign a = some true ↔ 0 < a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · simp [orderedEvaluationSign_neg ha, ha.not_gt]
  · simp [orderedEvaluationSign]
  · simp [orderedEvaluationSign_pos ha, ha]

private theorem lt_zero_iff_sign {a : K} :
    orderedEvaluationSign a = some false ↔ a < 0 := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · simp [orderedEvaluationSign_neg ha, ha]
  · simp [orderedEvaluationSign]
  · simp [orderedEvaluationSign_pos ha, ha.not_gt]

private theorem ordered_signTest_congr {a b : K} (h : orderedEvaluationSign a =
    orderedEvaluationSign b)
    (s : SignTest) :
    signTestInField s a ↔ signTestInField s b := by
  cases s
  · simp only [signTestInField, ← lt_zero_iff_sign, h]
  · simp only [signTestInField, ← not_lt, ← gt_zero_iff_sign, h]
  · simp only [signTestInField, ← orderedEvaluationSign_eq_none_iff, h]
  · simp only [signTestInField, ne_eq, ← orderedEvaluationSign_eq_none_iff, h]
  · simp only [signTestInField, ← not_lt, ← lt_zero_iff_sign, h]
  · simp only [signTestInField, ← gt_zero_iff_sign, h]

noncomputable section

variable [IsStrictOrderedRing K] [IsRealClosed K]

private def rootsOfTests {m : ℕ} (p : Fin m → Polynomial K) : Finset K :=
  Finset.univ.biUnion fun i => (p i).roots.toFinset

/-- A polynomial sign description is constant on any interval that avoids
all roots of its nonzero tests. -/
theorem signFormula_holds_iff_of_root_free
    (hK : RealAlgebraicSets.HasQuadraticFactors K) {m : ℕ} (p : Fin m → Polynomial K)
    (test : Fin m → SignTest) (f : SignFormula m) {a b : K} (hab : a ≤ b)
    (hgap : ∀ x ∈ Icc a b, ∀ i : Fin m, p i ≠ 0 → ¬(p i).IsRoot x) :
    f.holds (fun i => signTestInField (test i) ((p i).eval a)) ↔
      f.holds (fun i => signTestInField (test i) ((p i).eval b)) := by
  suffices he : (fun i => signTestInField (test i) ((p i).eval a)) =
      (fun i => signTestInField (test i) ((p i).eval b)) by rw [he]
  funext i
  by_cases hi : p i = 0
  · rw [hi, eval_zero, eval_zero]
  · exact propext (ordered_signTest_congr
      (ordered_polynomial_sign_eq_of_root_free hK hab (fun x hx => hgap x hx i hi)) (test i))

/-- Every univariate polynomial sign set is constant just to the right of zero. -/
theorem signFormula_holds_const_near_zero (hK : RealAlgebraicSets.HasQuadraticFactors K)
    {m : ℕ} (p : Fin m → Polynomial K) (tests : Fin m → SignTest) (f : SignFormula m) :
    ∃ δ > 0, ∀ a ∈ Ioo 0 δ, ∀ b ∈ Ioo 0 δ,
      f.holds (fun i => signTestInField (tests i) ((p i).eval a)) ↔
        f.holds (fun i => signTestInField (tests i) ((p i).eval b)) := by
  classical
  let R := (rootsOfTests p).filter (fun r => 0 < r)
  let δ := (insert 1 R).min' ⟨1, Finset.mem_insert_self _ _⟩
  have hR (x : K) (h : x ∈ insert 1 R) : 0 < x := by
    rcases Finset.mem_insert.mp h with rfl | ho
    · exact zero_lt_one
    · exact (Finset.mem_filter.mp ho).2
  have hδ : 0 < δ := hR _ (Finset.min'_mem _ _)
  have hfree (x : K) (hx : x ∈ Ioo 0 δ) (i : Fin m) (hi : p i ≠ 0) : ¬(p i).IsRoot x := by
    intro hroot
    have hr : x ∈ rootsOfTests p := Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Multiset.mem_toFinset.mpr ((mem_roots hi).mpr hroot)⟩
    have hmem : x ∈ insert 1 R := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hr, hx.1⟩)
    exact (not_le_of_gt hx.2) (Finset.min'_le _ _ hmem)
  refine ⟨δ, hδ, fun a ha b hb => ?_⟩
  rcases le_total a b with hab | hba
  · exact signFormula_holds_iff_of_root_free hK p tests f hab
      (fun x hx => hfree x ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩)
  · exact (signFormula_holds_iff_of_root_free hK p tests f hba
      (fun x hx => hfree x ⟨hb.1.trans_le hx.1, hx.2.trans_lt ha.2⟩)).symm

/-- A nonempty univariate polynomial sign set with a lower bound has
a greatest lower bound in the ordered real closed field. -/
theorem exists_isGLB_of_signFormula (hK : RealAlgebraicSets.HasQuadraticFactors K)
    {m : ℕ} (p : Fin m → Polynomial K) (tests : Fin m → SignTest) (f : SignFormula m)
    (S : Set K) (hS : ∀ x, x ∈ S ↔ f.holds (fun i => signTestInField (tests i) ((p i).eval x)))
    (hne : S.Nonempty) (hbounded : BddBelow S) :
    ∃ a : K, IsGLB S a := by
  classical
  obtain ⟨b, hb⟩ := hbounded
  let marks := insert b (rootsOfTests p)
  let lower := marks.filter (fun x => x ∈ lowerBounds S)
  have hlo : lower.Nonempty :=
    ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hb⟩⟩
  let a := lower.max' hlo
  have ha : a ∈ lowerBounds S := (Finset.mem_filter.mp (lower.max'_mem hlo)).2
  refine ⟨a, ha, ?_⟩
  intro z hz
  by_contra! haz
  obtain ⟨w, haw, hwz⟩ := exists_between haz
  let higher := marks.filter (fun x => a < x)
  have not_lower_of_higher (x : K) (hx : x ∈ higher) : x ∉ lowerBounds S := by
    intro h
    obtain ⟨hmark, hlt⟩ := Finset.mem_filter.mp hx
    exact (not_le_of_gt hlt) (lower.le_max' _ (Finset.mem_filter.mpr ⟨hmark, h⟩))
  have hreach : ∃ y ∈ S, ∀ r ∈ higher, y < r := by
    by_cases hn : higher.Nonempty
    · let r := higher.min' hn
      have hnot := not_lower_of_higher r (higher.min'_mem hn)
      have he : ∃ y ∈ S, y < r := by
        by_contra! h
        exact hnot h
      obtain ⟨y, hy, hyr⟩ := he
      exact ⟨y, hy, fun s hs => hyr.trans_le (higher.min'_le _ hs)⟩
    · obtain ⟨y, hy⟩ := hne
      exact ⟨y, hy, fun s hs => (hn ⟨s, hs⟩).elim⟩
  obtain ⟨y, hy, hr⟩ := hreach
  have hwy : w ≤ y := hwz.le.trans (hz hy)
  have hcell (t : K) (ht : t ∈ Icc w y) (i : Fin m) (hi : p i ≠ 0) : ¬(p i).IsRoot t := by
    intro hroot
    have hm : t ∈ marks := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Multiset.mem_toFinset.mpr ((mem_roots hi).mpr hroot)⟩)
    have htHigher : t ∈ higher := Finset.mem_filter.mpr ⟨hm, haw.trans_le ht.1⟩
    exact (not_lt_of_ge ht.2) (hr t htHigher)
  have hw : w ∈ S := (hS w).mpr ((signFormula_holds_iff_of_root_free hK p tests f hwy hcell).mpr
    ((hS y).mp hy))
  exact (not_le_of_gt hwz) (hz hw)

end

end PolynomialSystems
