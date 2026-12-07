import SchubertSandwich.RealAlgebraicSets.WeightedVariation

/-! # Displacement across finitely many smooth pieces -/

namespace RealAlgebraicSets

open Finset Set

private theorem sum_successive_changes {n : ℕ} (f : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, (f i.succ - f i.castSucc)) = f (Fin.last n) - f 0 := by
  rw [sum_sub_distrib]
  have ha := Fin.sum_univ_succ f
  have hb := Fin.sum_univ_castSucc f
  linarith

/-- A weighted speed bound on the open pieces of a finite interval
partition bounds displacement over the entire closed interval. -/
theorem abs_sub_le_piecewise_variation {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ) (g : ℝ → ℝ) (weight : ι → ℝ) {n : ℕ}
    (knot : Fin (n + 1) → ℝ) (hknots : StrictMono knot)
    (hw : ∀ j, 0 ≤ weight j)
    (hf : ∀ j, ContinuousOn (f j) (Icc (knot 0) (knot (Fin.last n))))
    (hg : ContinuousOn g (Icc (knot 0) (knot (Fin.last n))))
    (hbv : ∀ j, BoundedVariationOn (f j) (Icc (knot 0) (knot (Fin.last n))))
    (hdf : ∀ (i : Fin n) j, DifferentiableOn ℝ (f j) (Ioo (knot i.castSucc) (knot i.succ)))
    (hdg : ∀ i : Fin n, DifferentiableOn ℝ g (Ioo (knot i.castSucc) (knot i.succ)))
    (hbound : ∀ i : Fin n, ∀ t ∈ Ioo (knot i.castSucc) (knot i.succ),
      |deriv g t| ≤ ∑ j, weight j * |deriv (f j) t|) :
    |g (knot (Fin.last n)) - g (knot 0)| ≤
      ∑ j, weight j * (eVariationOn (f j) (Icc (knot 0) (knot (Fin.last n)))).toReal := by
  let I := Icc (knot 0) (knot (Fin.last n))
  have hmem (i : Fin (n + 1)) : knot i ∈ I :=
    ⟨hknots.monotone (Fin.zero_le i), hknots.monotone (Fin.le_last i)⟩
  have hsub (i : Fin n) : Icc (knot i.castSucc) (knot i.succ) ⊆ I :=
    Icc_subset_Icc (hmem i.castSucc).1 (hmem i.succ).2
  have hin (i : Fin n) : knot i.castSucc < knot i.succ := hknots (by simp)
  let V (j : ι) := variationOnFromTo (f j) I (knot 0)
  have hvar (i : Fin n) (j : ι) :
      (eVariationOn (f j) (Icc (knot i.castSucc) (knot i.succ))).toReal =
        V j (knot i.succ) - V j (knot i.castSucc) := by
    dsimp only [V]
    rw [variationOnFromTo.sub_right (hbv j).locallyBoundedVariationOn
      (hmem 0) (hmem i.succ) (hmem i.castSucc),
      variationOnFromTo.eq_of_le _ _ (hin i).le, inter_eq_right.mpr (hsub i)]
  have hpiece (i : Fin n) :
      |g (knot i.succ) - g (knot i.castSucc)| ≤
        ∑ j, weight j * (V j (knot i.succ) - V j (knot i.castSucc)) := by
    have h := abs_sub_endpoints_le_weighted_variation f g weight
      (hin i) hw (fun j => (hf j).mono (hsub i)) (hg.mono (hsub i))
      (fun j => (hbv j).mono (hsub i)) (hdf i) (hdg i) (hbound i)
    simpa only [hvar i] using h
  calc
    |g (knot (Fin.last n)) - g (knot 0)| =
        |∑ i : Fin n, (g (knot i.succ) - g (knot i.castSucc))| := by
      have hsum : (∑ i : Fin n, (g (knot i.succ) - g (knot i.castSucc))) =
          g (knot (Fin.last n)) - g (knot 0) :=
        sum_successive_changes (fun i => g (knot i))
      rw [hsum]
    _ ≤ ∑ i : Fin n, |g (knot i.succ) - g (knot i.castSucc)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j, weight j * (V j (knot i.succ) - V j (knot i.castSucc)) :=
      sum_le_sum fun i _ => hpiece i
    _ = ∑ j, weight j * (eVariationOn (f j) I).toReal := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      have hsum : (∑ i : Fin n, (V j (knot i.succ) - V j (knot i.castSucc))) =
          V j (knot (Fin.last n)) - V j (knot 0) :=
        sum_successive_changes (fun i => V j (knot i))
      rw [← mul_sum, hsum]
      simp [V, I, variationOnFromTo.self, variationOnFromTo.eq_of_le _ _ (hmem 0).2]

end RealAlgebraicSets
