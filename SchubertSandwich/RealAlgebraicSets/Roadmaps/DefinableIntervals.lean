import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmConnectedLimits
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedRootOrdinalFormula

/-! # Definable connectedness on the line -/

namespace PolynomialSystems.PolynomiallyDefinableSet

open MvPolynomial

variable {K : Type*} [Field K] [LinearOrder K]

/-- The polynomial description of a closed scalar interval. -/
noncomputable def closedInterval (a b : K) : PolynomiallyDefinableSet K 1 :=
  ⟨2, Fin.cons a (fun _ => b),
    .quantifierFree (.conj (.test .ge (X 0 - X 1)) (.test .ge (X 2 - X 0)))⟩

/-- Interpret the closed interval description as a scalar interval. -/
theorem scalars_closedInterval [IsStrictOrderedRing K] (a b : K) :
    (closedInterval a b).scalars = Set.Icc a b := by
  ext x
  change (0 ≤ eval₂ (Int.castRingHom K) (Fin.cons x (Fin.cons a (fun _ => b))) (X 0 - X 1) ∧
    0 ≤ eval₂ (Int.castRingHom K) (Fin.cons x (Fin.cons a (fun _ => b))) (X 2 - X 0)) ↔ _
  rw [eval₂_subtraction, eval₂_subtraction]
  simp only [eval₂_X]
  change (0 ≤ x - a ∧ 0 ≤ b - x) ↔ x ∈ Set.Icc a b
  simp only [Set.mem_Icc, sub_nonneg]

/-- Scalar interpretation is point interpretation on the one-coordinate vectors. -/
theorem mem_scalars_iff (S : PolynomiallyDefinableSet K 1) (t : K) :
    t ∈ S.scalars ↔ (fun _ => t) ∈ S.points := Iff.rfl

/-- Intersection of formulas also intersects their scalar interpretations. -/
theorem scalars_inter (A B : PolynomiallyDefinableSet K 1) :
    (A.inter B).scalars = A.scalars ∩ B.scalars := by
  ext x
  exact (A.inter B).mem_scalars_iff x |>.trans (A.mem_inter_iff B _)

end PolynomialSystems.PolynomiallyDefinableSet

namespace RealAlgebraicSets

open Set PolynomialSystems PolynomiallyDefinableSet

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

/-- Closed intervals are definably connected, including over the
non-Archimedean real closed fields used for taking limits. -/
theorem isDefinablyConnected_closedInterval (hK : HasQuadraticFactors K)
    {a b : K} (hab : a ≤ b) :
    IsDefinablyConnected {x : Fin 1 → K | x 0 ∈ Icc a b} := by
  classical
  let S : Set (Fin 1 → K) := {x | x 0 ∈ Icc a b}
  let vec (t : K) : Fin 1 → K := fun _ => t
  have hvec (x : Fin 1 → K) : vec (x 0) = x := by
    funext i
    exact congrArg x (Fin.eq_zero i).symm
  refine ⟨⟨vec a, le_rfl, hab⟩, ?_⟩
  intro U V hU hV hcover hdisj hneU hneV
  have hside (U V : PolynomiallyDefinableSet K 1)
      (hU : BoxOpenWithin S U.points) (hV : BoxOpenWithin S V.points)
      (hcv : S ⊆ U.points ∪ V.points) (hd : Disjoint (S ∩ U.points) (S ∩ V.points))
      (x y : K) (hx : vec x ∈ S ∩ U.points) (hy : vec y ∈ S ∩ V.points) (hxy : x ≤ y) : False := by
    let W := V.inter (closedInterval x y)
    have hW : W.scalars = V.scalars ∩ Icc x y := by
      change (V.inter (closedInterval x y)).scalars = _
      rw [scalars_inter, scalars_closedInterval]
    have hyW : y ∈ W.scalars := by rw [hW]; exact ⟨hy.2, hxy, le_rfl⟩
    obtain ⟨l, hl⟩ := W.scalars_exists_isGLB hK ⟨y, hyW⟩ ⟨x, fun _ ht => (hW ▸ ht).2.1⟩
    have hxl : x ≤ l := hl.2 (fun _ ht => (hW ▸ ht).2.1)
    have hly : l ≤ y := hl.1 hyW
    have hlS : vec l ∈ S := ⟨hx.1.1.trans hxl, hly.trans hy.1.2⟩
    have hnear (r : K) (hr : 0 < r) : ∃ t ∈ W.scalars, |t - l| < r := by
      have hnr : l + r ∉ lowerBounds W.scalars := fun h => (not_le_of_gt (lt_add_of_pos_right l hr))
        (hl.2 h)
      change ¬∀ t ∈ W.scalars, l + r ≤ t at hnr
      push Not at hnr
      obtain ⟨t, ht, hlt⟩ := hnr
      refine ⟨t, ht, ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr (hl.1 ht))]
      exact sub_lt_iff_lt_add.mpr (hlt.trans_eq (add_comm l r))
    rcases hcv hlS with hlU | hlV
    · obtain ⟨r, hr, hbox⟩ := hU (vec l) ⟨hlS, hlU⟩
      obtain ⟨t, ht, htl⟩ := hnear r hr
      obtain ⟨htV, hxt, hty⟩ := hW ▸ ht
      have htS : vec t ∈ S := ⟨hx.1.1.trans hxt, hty.trans hy.1.2⟩
      exact Set.disjoint_left.mp hd ⟨htS, hbox _ htS (fun _ => htl)⟩ ⟨htS, htV⟩
    · have hlx : x < l := lt_of_le_of_ne hxl (fun he =>
        have h : vec x ∈ S ∩ V.points := he.symm ▸ ⟨hlS, hlV⟩
        Set.disjoint_left.mp hd hx h)
      obtain ⟨r, hr, hbox⟩ := hV (vec l) ⟨hlS, hlV⟩
      let t := (max x (l - r) + l) / 2
      have hlt : t < l := by
        dsimp [t]
        linarith [max_lt_iff.mpr ⟨hlx, sub_lt_self l hr⟩]
      have hxt : x ≤ t := by dsimp [t]; linarith [le_max_left x (l - r)]
      have htS : vec t ∈ S := ⟨hx.1.1.trans hxt, (hlt.le.trans hly).trans hy.1.2⟩
      have htl : |t - l| < r := by
        rw [abs_of_neg (sub_neg.mpr hlt)]
        dsimp [t]
        linarith [le_max_right x (l - r)]
      have htV : vec t ∈ V.points := hbox _ htS (fun _ => htl)
      have htW : t ∈ W.scalars := by rw [hW]; exact ⟨htV, hxt, hlt.le.trans hly⟩
      exact (not_le_of_gt hlt) (hl.1 htW)
  obtain ⟨x, hx⟩ := hneU
  obtain ⟨y, hy⟩ := hneV
  rw [← hvec x] at hx
  rw [← hvec y] at hy
  rcases le_total (x 0) (y 0) with h | h
  · exact hside U V hU hV hcover hdisj _ _ hx hy h
  · exact hside V U hV hU (by rwa [union_comm]) hdisj.symm _ _ hy hx h

end RealAlgebraicSets
