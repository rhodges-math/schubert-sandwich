import SchubertSandwich.RealAlgebraicSets.RoadmapProof.CurveABounds

/-! # Every fiber point is a standard part of a deformed zero

Every box around a real zero contains a point where the fiber polynomial is nonzero. On the
segment between the two points, the deformed polynomial changes sign. The definable neighborhood
characterization of standard parts then gives a deformed zero with the prescribed standard part.
-/

namespace RealAlgebraicSets.RoadmapProof

open Set MvPolynomial PolynomialSystems RealAlgebraicSets

attribute [local instance] isRealClosed_real

variable {k : ℕ}

/-- A polynomial restricted to the line through `x` in the direction `w - x`. -/
private noncomputable def linePolynomial (q : MvPolynomial (Fin (k + 1)) ℝ) (x w : Fin (k + 1) →
  ℝ) :
    Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (w i
    - x i)) q

private theorem eval_linePolynomial (q : MvPolynomial (Fin (k + 1)) ℝ) (x w : Fin (k + 1) → ℝ) (t
  : ℝ) :
    (linePolynomial q x w).eval t = MvPolynomial.eval (fun i => x i + t * (w i - x i)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [linePolynomial]
  | add p q hp hq => simpa only [linePolynomial, MvPolynomial.eval₂_add, Polynomial.eval_add,
      MvPolynomial.eval_add] using congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
    rw [linePolynomial, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C,
      MvPolynomial.eval_mul, MvPolynomial.eval_X]
    exact congrArg (· * (x i + t * (w i - x i))) hp

/-- A polynomial that does not vanish at `w` has nonzero values arbitrarily close to `x`. -/
theorem exists_near_nonzero_of_eval_ne_zero (q : MvPolynomial (Fin (k + 1)) ℝ)
    (x w : Fin (k + 1) → ℝ) (hw : eval w q ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Fin (k + 1) → ℝ, eval y q ≠ 0 ∧ ∀ i, |y i - x i| < ε := by
  classical
  let L := linePolynomial q x w
  have h1 : L.eval 1 ≠ 0 := by
    rw [eval_linePolynomial]
    simpa using hw
  have hL : L ≠ 0 := fun h => h1 (by rw [h, Polynomial.eval_zero])
  let B := ∑ i, |w i - x i| + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) one_pos
  have hδ : 0 < ε / B := div_pos hε hB
  obtain ⟨t, ⟨ht, hnot⟩⟩ := ((Set.Ioo_infinite hδ).sdiff (L.roots.toFinset.finite_toSet)).nonempty
  refine ⟨fun i => x i + t * (w i - x i), ?_, fun i => ?_⟩
  · rw [← eval_linePolynomial]
    intro h0
    exact hnot (by simpa [Polynomial.mem_roots hL] using h0)
  · have hi : |w i - x i| < B :=
      lt_add_of_le_of_pos (Finset.single_le_sum (f := fun i => |w i - x i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)) one_pos
    rw [add_sub_cancel_left, abs_mul, abs_of_pos ht.1]
    calc t * |w i - x i| ≤ t * B := mul_le_mul_of_nonneg_left hi.le ht.1.le
      _ < ε / B * B := mul_lt_mul_of_pos_right ht.2 hB
      _ = ε := div_mul_cancel₀ ε hB.ne'

/-- The enclosing height is negative on the bounded real fiber. -/
theorem eval_diagonalEnclosingHeight_neg {r : ℝ} {d' : ℕ} (heven : Even d') {M₀ : ℝ}
    (hM : (k + 1) * (r ^ d' + r ^ 2) < M₀) (x : Fin (k + 1) → ℝ) (hx : ∀ i, |x i| ≤ r) :
    eval x (diagonalEnclosingHeight k d' 1 1 M₀) < 0 := by
  have h1 : ∀ i, x i ^ d' ≤ r ^ d' := fun i => by
    rw [← heven.pow_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx i) d'
  have h2 : ∀ i, x i ^ 2 ≤ r ^ 2 := fun i => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
  have hs1 : ∑ i, x i ^ d' ≤ (k + 1) * r ^ d' := by
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h1 i)
  have hs2 : ∑ i : Fin k, x i.succ ^ 2 ≤ k * r ^ 2 := by
    simpa using Finset.sum_le_sum (fun (i : Fin k) (_ : i ∈ Finset.univ) => h2 i.succ)
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  simp only [diagonalEnclosingHeight, map_one, one_mul, eval_sub, eval_add, eval_C,
    map_sum, map_pow, eval_X]
  nlinarith

/-- **Lemma A4c.** Every real zero of the fiber is the standard part of a zero of the deformation
(given by any definable description `S` of the zero set of the deformation). -/
theorem mem_standardPartImage_fiberDeformation (p : MvPolynomial (Fin (k + 2)) ℝ) {r : ℝ}
    (hV : ∀ x : Fin (k + 2) → ℝ, eval x p = 0 → ∀ i, |x i| ≤ r) {d' : ℕ} (heven : Even d') {M₀ : ℝ}
    (hM : (k + 1) * (r ^ d' + r ^ 2) < M₀) (s : ℝ) (x : Fin (k + 1) → ℝ)
    (hx : eval (Fin.cons s x) p = 0) (S : PolynomiallyDefinableSet (InfinitesimalField ℝ) (k + 1))
    (hS : S.points = {z | eval z (fiberDeformation p M₀ d' s) = 0}) :
    x ∈ standardPartImage (infinitesimalFieldConstant ℝ) S.points := by
  let ι := infinitesimalFieldConstant ℝ
  have hι := infinitesimalFieldConstant_strictMono ℝ
  have hQE := hasQuadraticFactors_infinitesimalField hasQuadraticFactors_real
  rw [mem_standardPartImage_iff_neighborhood hQE ι hι (boundedInfinitesimalParameter_pos ℝ)
    (boundedParameter_infinitesimalOver ℝ) S x]
  intro ε hε
  rw [S.mem_radiusQuery_iff]
  refine ⟨by simpa using hι hε, ?_⟩
  have hxr : ∀ i, |x i| ≤ r := fun i => by simpa using hV _ hx i.succ
  -- a nonzero value of the fiber polynomial `ε`-close to `x`
  let w : Fin (k + 1) → ℝ := fun _ => r + 1
  have hw : eval w (fiberPolynomial p s) ≠ 0 := by
    rw [eval_fiberPolynomial]
    intro h0
    have h := hV _ h0 (0 : Fin (k + 1)).succ
    rw [Fin.cons_succ] at h
    have hr : 0 ≤ r := (abs_nonneg _).trans (hxr 0)
    simp only [w, abs_of_pos (by linarith : (0 : ℝ) < r + 1)] at h
    linarith
  obtain ⟨y, hy0, hyx⟩ := exists_near_nonzero_of_eval_ne_zero _ x w hw hε
  have hxz : eval x (fiberPolynomial p s ^ 2) = 0 := by
    rw [eval_pow, eval_fiberPolynomial, hx]; ring
  have hyz : 0 < eval y (fiberPolynomial p s ^ 2) := by
    rw [eval_pow]; exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hy0))
  obtain ⟨t, ht, hz⟩ := exists_sampling_root_on_segment hQE ι hι
    (boundedInfinitesimalParameter_pos ℝ) (boundedParameter_infinitesimalOver ℝ)
    (fiberPolynomial p s ^ 2) (diagonalEnclosingHeight k d' 1 1 M₀) x y hxz
    (eval_diagonalEnclosingHeight_neg heven hM x hxr) hyz
  refine ⟨fun i => ι (x i) + t * (ι (y i) - ι (x i)), by rw [hS]; exact hz, fun i => ?_⟩
  have habs : ∀ a : ℝ, |ι a| = ι |a| := fun a => by
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (by simpa only [map_zero] using hι.monotone h)]
    · rw [abs_of_nonpos h, abs_of_nonpos (by simpa only [map_zero] using hι.monotone h), map_neg]
  change |ι (x i) + t * (ι (y i) - ι (x i)) - ι (x i)| < ι ε
  rw [add_sub_cancel_left, abs_mul, abs_of_pos ht.1, ← map_sub, habs]
  have hm : 0 ≤ ι |y i - x i| := by simpa only [map_zero] using hι.monotone (abs_nonneg _)
  exact (mul_le_of_le_one_left hm ht.2.le).trans_lt (hι (hyx i))

end RealAlgebraicSets.RoadmapProof
