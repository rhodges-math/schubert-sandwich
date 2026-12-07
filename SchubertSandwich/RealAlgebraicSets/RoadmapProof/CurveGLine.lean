import SchubertSandwich.RealAlgebraicSets.RoadmapProof.CurveGBand

/-! # Distinguished heights on the line

For a bounded real algebraic set on the line, add the roots of the polynomial to the band
heights. Every fiber outside the resulting finite set is empty.
-/

namespace RealAlgebraicSets.RoadmapProof

open Set

/-- The number of exceptional heights on the line. -/
def lineHeightBound (d : ℕ) : ℕ := 11 * d + 20

/-- The band count of `exists_bandProperty` in ambient dimension one. -/
theorem bandCount_line (d : ℕ) :
    ∑ j : Fin (0 + 1 + 1), (1 + 1) ^ j.val * ((2 * d + 4) * (j.val + 1)) ^ (0 + 1) = 10 * d + 20
      := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Fin.val_zero, Fin.val_succ]
  ring

/-- **K0.** On the line, the band heights together with the real roots of `p` form a set `H` of at
most `11 d + 20` heights, outside of which every fiber is empty, and which satisfies the band
clause. -/
theorem exists_line_heights (d : ℕ) (p : MvPolynomial (Fin (0 + 1)) ℝ) (hp : p.totalDegree ≤ d)
    (hV : Bornology.IsBounded (algebraicZeroSet p)) :
    ∃ H : Finset ℝ, H.card ≤ lineHeightBound d ∧
      (∀ s, s ∉ H → firstFiber (algebraicZeroSet p) s = ∅) ∧
      CurveBandProperty (algebraicZeroSet p) H := by
  classical
  obtain ⟨H₀, hH₀, hband⟩ := exists_bandProperty 0 d p hp hV
  rw [bandCount_line] at hH₀
  let q : Polynomial ℝ :=
    Polynomial.map (MvPolynomial.eval (Fin.elim0 : Fin 0 → ℝ)) (MvPolynomial.finSuccEquiv ℝ 0 p)
  have hq : ∀ s : ℝ, q.eval s = MvPolynomial.eval (Fin.cons s Fin.elim0 : Fin (0 + 1) → ℝ) p :=
    fun s => (MvPolynomial.eval_eq_eval_mv_eval' _ _ _).symm
  have hqdeg : q.natDegree ≤ d := Polynomial.natDegree_map_le.trans
    ((MvPolynomial.natDegree_finSuccEquiv p).le.trans
      ((MvPolynomial.degreeOf_le_totalDegree p 0).trans hp))
  have hofLp : ∀ (s : ℝ) (x : EuclideanSpace ℝ (Fin (0 + 1))), x 0 = s →
      x.ofLp = (Fin.cons s Fin.elim0 : Fin (0 + 1) → ℝ) := by
    intro s x hx
    funext j
    refine Fin.cases ?_ (fun i => i.elim0) j
    rw [Fin.cons_zero]
    exact hx
  have hq0 : q ≠ 0 := by
    intro h0
    obtain ⟨r, hr⟩ := (isBounded_iff_forall_norm_le).1 hV
    let x : EuclideanSpace ℝ (Fin (0 + 1)) :=
      WithLp.toLp 2 (Fin.cons (|r| + 1) Fin.elim0 : Fin (0 + 1) → ℝ)
    have hx : x ∈ algebraicZeroSet p := by
      change MvPolynomial.eval x.ofLp p = 0
      rw [WithLp.ofLp_toLp, ← hq, h0, Polynomial.eval_zero]
    have h1 := PiLp.norm_apply_le x 0
    have h2 := hr x hx
    have h3 : ‖x 0‖ = |r| + 1 := by
      change ‖(Fin.cons (|r| + 1) Fin.elim0 : Fin (0 + 1) → ℝ) 0‖ = |r| + 1
      rw [Fin.cons_zero, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h4 := le_abs_self r
    linarith
  refine ⟨H₀ ∪ q.roots.toFinset, ?_, ?_, hband.mono Finset.subset_union_left⟩
  · refine (Finset.card_union_le _ _).trans ?_
    have := (Multiset.toFinset_card_le q.roots).trans ((Polynomial.card_roots' q).trans hqdeg)
    unfold lineHeightBound
    omega
  · intro s hs
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx => hs ?_
    have hx0 : MvPolynomial.eval x.ofLp p = 0 := hx.1
    rw [hofLp s x hx.2, ← hq] at hx0
    exact Finset.mem_union_right _
      (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hq0).2 hx0))

/-- **K0 in the shape of `CurveSegments`** (case `k = 0`): no curves, and the heights of
`exists_line_heights`, for every bound `B ≥ 11 d + 20`. -/
theorem curveSegments_line (d B : ℕ) (p : MvPolynomial (Fin (0 + 1)) ℝ) (hp : p.totalDegree ≤ d)
    (hV : Bornology.IsBounded (algebraicZeroSet p)) (hB : lineHeightBound d ≤ B) :
    let V := algebraicZeroSet p
    ∃ (H : Finset ℝ) (m : ℕ) (curves : Fin m → CoordinateArc (0 + 1) B),
      H.card ≤ B ∧ m ≤ B ∧
      (∀ j, (curves j).lo < (curves j).hi) ∧
      (∀ j, Disjoint (Ioo (curves j).lo (curves j).hi) (H : Set ℝ)) ∧
      (∀ j, ∀ t ∈ Icc (curves j).lo (curves j).hi, (curves j).path t 0 = t) ∧
      (∀ j, (curves j).image ⊆ V) ∧
      (∀ s, s ∉ H → ∀ x ∈ firstFiber V s, ∃ j, s ∈ Icc (curves j).lo (curves j).hi ∧
        (curves j).path s ∈ connectedComponentIn (firstFiber V s) x) ∧
      (∀ a b c, c ∈ Icc a b → (H : Set ℝ) ∩ Icc a b ⊆ {c} →
        ∀ x ∈ firstBand V a b,
          (connectedComponentIn (firstBand V a b) x ∩ {y | y 0 = c}).Nonempty ∧
          ∀ z ∈ connectedComponentIn (firstBand V a b) x ∩ {y | y 0 = c},
            connectedComponentIn (firstBand V a b) x ∩ {y | y 0 = c} =
              connectedComponentIn (firstFiber V c) z) := by
  intro V
  obtain ⟨H, hH, hempty, hband⟩ := exists_line_heights d p hp hV
  refine ⟨H, 0, Fin.elim0, hH.trans hB, Nat.zero_le _, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0, fun j => j.elim0, ?_, hband⟩
  intro s hs x hx
  have hx' : x ∈ firstFiber (algebraicZeroSet p) s := hx
  rw [hempty s hs] at hx'
  exact absurd hx' (Set.notMem_empty x)

end RealAlgebraicSets.RoadmapProof
