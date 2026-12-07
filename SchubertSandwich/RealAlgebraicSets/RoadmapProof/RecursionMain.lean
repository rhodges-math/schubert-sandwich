import SchubertSandwich.RealAlgebraicSets.RoadmapProof.RecursionStep

/-! # Recursion of the roadmap: `CurveSegments` implies `RoadmapArcs`

Induction on the dimension (Basu, Pollack and Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed.,
Proposition 15.7), starting from `ℝ^0`, where a zero set is empty or a point. With `L = max 2 d *
max 2 n`
and `c0` the constant of `CurveSegments`, the roadmap in `ℝ^n` has at most `(card A + 1) * 6^n *
2^(2 n L^c0)`
arcs of degree at most `2^(L^c0)`; both are at most `roadmapPathBound n d (c0 + 3)`.
-/

namespace RealAlgebraicSets.RoadmapProof

open Set

/-- The base case: in `ℝ^0` a zero set is empty or the single point. -/
theorem roadmapFinset_zero {d N D : ℕ} (hN : 1 ≤ N) : RoadmapFinset 0 d N D := by
  classical
  intro p _ _ A hA
  have hsub : ∀ y z : EuclideanSpace ℝ (Fin 0), y = z := fun y z => by
    ext i
    exact i.elim0
  by_cases hV : (algebraicZeroSet p).Nonempty
  · obtain ⟨x, hx⟩ := hV
    let γ : CoordinateArc 0 D :=
      { lo := 0, hi := 0, le := le_rfl, path := fun _ => x, continuousOn := continuousOn_const,
        eqn := Fin.elim0, eqn_ne := fun i => i.elim0, eqn_degree := fun i => i.elim0,
        root := fun _ _ i => i.elim0 }
    have hU : (⋃ γ' ∈ ({γ} : Finset (CoordinateArc 0 D)), γ'.image) = {x} := by
      ext y
      simp only [Finset.mem_singleton, iUnion_iUnion_eq_left, mem_singleton_iff]
      constructor
      · intro _
        exact hsub y x
      · rintro rfl
        exact ⟨0, ⟨le_rfl, le_rfl⟩, rfl⟩
    refine ⟨{γ}, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_singleton]
      nlinarith
    · intro γ' hγ'
      rw [Finset.mem_singleton.1 hγ']
      rintro y ⟨t, -, rfl⟩
      exact hx
    · intro y _
      rw [hU, hsub y x]
      exact mem_singleton x
    · intro y hy
      rw [hU, inter_eq_right.2 (singleton_subset_iff.2 (by
        rw [hsub x y]
        exact mem_connectedComponentIn hy))]
      exact isConnected_singleton
  · refine ⟨∅, by simp, by simp, ?_, ?_⟩
    · intro y hy
      exact absurd ⟨y, hA hy⟩ hV
    · intro y hy
      exact absurd ⟨y, hy⟩ hV

/-- The base of the bounds. -/
def boundBase (d n : ℕ) : ℕ := max 2 d * max 2 n

/-- The number of arcs per input point in dimension `n`. -/
def arcCount (c0 d n : ℕ) : ℕ := 6 ^ n * 2 ^ (2 * n * boundBase d n ^ c0)

/-- The base of the recursion bound increases with the dimension. -/
theorem boundBase_mono (d : ℕ) {n n' : ℕ} (h : n ≤ n') : boundBase d n ≤ boundBase d n' :=
  Nat.mul_le_mul_left _ (max_le_max le_rfl h)

/-- The base of the recursion bound is at least four. -/
theorem four_le_boundBase (d n : ℕ) : 4 ≤ boundBase d n :=
  Nat.mul_le_mul (le_max_left 2 d) (le_max_left 2 n)

/-- The dimension is at most the base of the recursion bound. -/
theorem le_boundBase (d n : ℕ) : n ≤ boundBase d n :=
  (le_max_right 2 n).trans (Nat.le_mul_of_pos_left _ (by have := le_max_left 2 d; omega))

/-- The arc count at the next dimension satisfies the recursion estimate. -/
theorem arcCount_succ_le (c0 d k : ℕ) :
    6 * arcCount c0 d k * roadmapPathBound (k + 1) d c0 ^ 2 ≤ arcCount c0 d (k + 1) := by
  unfold arcCount roadmapPathBound
  have hmono : boundBase d k ^ c0 ≤ boundBase d (k + 1) ^ c0 :=
    Nat.pow_le_pow_left (boundBase_mono d (Nat.le_succ k)) c0
  have hexp : 2 * k * boundBase d k ^ c0 + (max 2 d * max 2 (k + 1)) ^ c0 * 2 ≤
      2 * (k + 1) * boundBase d (k + 1) ^ c0 := by
    change 2 * k * boundBase d k ^ c0 + boundBase d (k + 1) ^ c0 * 2 ≤ _
    nlinarith
  calc 6 * (6 ^ k * 2 ^ (2 * k * boundBase d k ^ c0)) * (2 ^ (max 2 d * max 2 (k + 1)) ^ c0) ^ 2
      = 6 ^ (k + 1) * 2 ^ (2 * k * boundBase d k ^ c0 + (max 2 d * max 2 (k + 1)) ^ c0 * 2) := by
        rw [pow_add, ← pow_mul, pow_succ]
        ring
    _ ≤ 6 ^ (k + 1) * 2 ^ (2 * (k + 1) * boundBase d (k + 1) ^ c0) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hexp)

/-- Roadmaps in every dimension, with the explicit bounds. -/
theorem roadmapFinset_all {c0 : ℕ} (hCS : CurveSegmentsWith c0) (d : ℕ) :
    ∀ n, RoadmapFinset n d (arcCount c0 d n) (2 ^ (boundBase d n ^ c0)) := by
  intro n
  induction n with
  | zero => exact roadmapFinset_zero (by simp [arcCount])
  | succ k ih =>
    refine roadmapFinset_succ hCS ih (Nat.one_le_iff_ne_zero.2 (by simp [arcCount]))
      (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left (boundBase_mono d (Nat.le_succ k))
        c0))
      le_rfl (Nat.one_le_two_pow) (arcCount_succ_le c0 d k)

/-- The arc count is bounded by a single exponential of polynomial exponent. -/
theorem arcCount_le (c0 d n : ℕ) : arcCount c0 d n ≤ roadmapPathBound n d (c0 + 3) := by
  unfold arcCount roadmapPathBound
  change _ ≤ 2 ^ boundBase d n ^ (c0 + 3)
  set L := boundBase d n
  have hL4 : 4 ≤ L := four_le_boundBase d n
  have hnL : n ≤ L := le_boundBase d n
  have hL1 : 1 ≤ L ^ c0 := Nat.one_le_pow _ _ (by omega)
  have h6 : 6 ^ n ≤ 2 ^ (3 * n) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) n
  have hexp : 3 * n + 2 * n * L ^ c0 ≤ L ^ (c0 + 3) := by
    have h5 : 5 ≤ L ^ 2 := by nlinarith
    calc 3 * n + 2 * n * L ^ c0 ≤ 5 * n * L ^ c0 := by nlinarith
      _ ≤ L ^ 2 * L * L ^ c0 := by gcongr
      _ = L ^ (c0 + 3) := by ring
  calc 6 ^ n * 2 ^ (2 * n * L ^ c0) ≤ 2 ^ (3 * n) * 2 ^ (2 * n * L ^ c0) :=
      Nat.mul_le_mul_right _ h6
    _ = 2 ^ (3 * n + 2 * n * L ^ c0) := (pow_add _ _ _).symm
    _ ≤ 2 ^ L ^ (c0 + 3) := Nat.pow_le_pow_right (by norm_num) hexp

/-- The degree bound is bounded by the same exponential envelope. -/
theorem degreeBound_le (c0 d n : ℕ) : 2 ^ (boundBase d n ^ c0) ≤ roadmapPathBound n d (c0 + 3) := by
  unfold roadmapPathBound
  change _ ≤ 2 ^ boundBase d n ^ (c0 + 3)
  have hL4 := four_le_boundBase d n
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))

/-- **Recursion** (Proposition 15.7): distinguished curve segments give roadmaps made of
coordinate arcs. -/
theorem roadmapArcs_of_curveSegments (h : CurveSegments) : RoadmapArcs := by
  obtain ⟨c0, hCS⟩ := h
  refine ⟨c0 + 3, fun n d p hp hbdd A hA => ?_⟩
  obtain ⟨R, hRcard, hRin, hRA, hRconn⟩ := roadmapFinset_all hCS d n p hp hbdd A hA
  let e := R.equivFin
  let arcs : Fin R.card → CoordinateArc n (roadmapPathBound n d (c0 + 3)) := fun i =>
    (e.symm i).1.weaken (degreeBound_le c0 d n)
  have hU : (⋃ i, (arcs i).image) = ⋃ γ ∈ R, γ.image := by
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨(e.symm i).1, (e.symm i).2, hi⟩
    · rintro ⟨γ, hγ, hy⟩
      refine ⟨e ⟨γ, hγ⟩, ?_⟩
      simpa [arcs] using hy
  refine ⟨R.card, arcs, hRcard.trans (Nat.mul_le_mul_left _ (arcCount_le c0 d n)),
    fun i => hRin _ (e.symm i).2, hU ▸ hRA, fun x hx => hU ▸ hRconn x hx⟩

end RealAlgebraicSets.RoadmapProof
