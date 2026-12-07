import SchubertSandwich.RealAlgebraicSets.RoadmapProof.CurveBBranches
import SchubertSandwich.RealAlgebraicSets.RoadmapProof.CurveC1Eliminant
import SchubertSandwich.RealAlgebraicSets.RoadmapProof.Statement

/-! # Size and degree bounds for the distinguished curves

The bounds on the equation bidegrees, the number of exceptional heights and the number of arcs
are at most the roadmap bound with exponent eight. First bound the bidegrees by a single
exponential, then use that bound as the base for the height and arc counts.
-/

namespace RealAlgebraicSets.RoadmapProof

/-- The bidegree bound of the coordinate equations of the curves (ambient space `ℝ^(k+2)`). -/
def curveEqnBound (k d : ℕ) : ℕ :=
  (2 * d + 4) ^ (k + 1) * (2 * d * (1 + (k + 1) * (2 * d + 4))) + (2 * d + 4) ^ (k + 1) + 1

/-- The bound on the number of exceptional heights: band heights, branch cuts, rigidity zeros and
the
two outer heights. -/
def curveHeightBound (k d : ℕ) : ℕ :=
  (∑ j : Fin (k + 1 + 1 + 1), (1 + 1) ^ j.val * ((2 * d + 4) * (j.val + 1)) ^ (k + 1 + 1)) +
    (k + 1) * branchCutBound (curveEqnBound k d) + elimBound k d (curveEqnBound k d) + 2

/-- The bound on the number of curves: gaps times branch tuples. -/
def curveCountBound (k d : ℕ) : ℕ :=
  curveHeightBound k d * curveHeightBound k d * curveEqnBound k d ^ (k + 1)

section Kit

variable {U x y a b : ℕ}

/-- Bound a sum by increasing the combined exponent by one. -/
theorem le_pow_add' (hU : 2 ≤ U) (hx : x ≤ U ^ a) (hy : y ≤ U ^ b) : x + y ≤ U ^ (a + b + 1) := by
  have h1 : U ^ a ≤ U ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : U ^ b ≤ U ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ]
  nlinarith

/-- The product of two power bounds has the sum of their exponents. -/
theorem le_pow_mul' (hx : x ≤ U ^ a) (hy : y ≤ U ^ b) : x * y ≤ U ^ (a + b) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

/-- Taking a power multiplies its exponent bound. -/
theorem le_pow_pow' {n A : ℕ} (hU : 1 ≤ U) (hx : x ≤ U ^ a) (hn : n ≤ A) : x ^ n ≤ U ^ (a * A) :=
  (Nat.pow_le_pow_left hx n).trans (by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hU (Nat.mul_le_mul_left a hn))

/-- An increase in the exponent preserves the bound. -/
theorem le_pow_mono' (hU : 1 ≤ U) (hx : x ≤ U ^ a) (hab : a ≤ b) : x ≤ U ^ b :=
  hx.trans (Nat.pow_le_pow_right hU hab)

end Kit

/-- The final absorption: `(2 ^ (A ^ 4)) ^ e ≤ 2 ^ (A ^ 8)` for `e ≤ 64 A` and `A ≥ 4`. -/
theorem le_two_pow_of_le_pow {x A e : ℕ} (hA : 4 ≤ A) (hx : x ≤ (2 ^ (A ^ 4)) ^ e)
    (he : e ≤ 64 * A) : x ≤ 2 ^ (A ^ 8) := by
  refine hx.trans ?_
  rw [← pow_mul]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have h64 : 4 ^ 3 ≤ A ^ 3 := Nat.pow_le_pow_left hA 3
  calc A ^ 4 * e ≤ A ^ 4 * (64 * A) := Nat.mul_le_mul_left _ he
    _ = 4 ^ 3 * A ^ 5 := by ring
    _ ≤ A ^ 3 * A ^ 5 := Nat.mul_le_mul_right _ h64
    _ = A ^ 8 := by ring

/-- The three bounds of the curve segments are absorbed by `roadmapPathBound (k + 2) d 8`. -/
theorem curveBounds_le (k d : ℕ) :
    curveEqnBound k d ≤ roadmapPathBound (k + 1 + 1) d 8 ∧
      curveHeightBound k d ≤ roadmapPathBound (k + 1 + 1) d 8 ∧
      curveCountBound k d ≤ roadmapPathBound (k + 1 + 1) d 8 := by
  unfold roadmapPathBound
  set A := max 2 d * max 2 (k + 1 + 1) with hAdef
  have ha2 : 2 ≤ max 2 d := le_max_left _ _
  have hda : d ≤ max 2 d := le_max_right _ _
  have hb2 : 2 ≤ max 2 (k + 1 + 1) := le_max_left _ _
  have hkb : k + 1 + 1 ≤ max 2 (k + 1 + 1) := le_max_right _ _
  have hAa : max 2 d * 2 ≤ A := Nat.mul_le_mul_left _ hb2
  have hAb : 2 * max 2 (k + 1 + 1) ≤ A := Nat.mul_le_mul_right _ ha2
  have hA4 : 4 ≤ A := by omega
  -- first base: `S = 2 ^ (2 A)`
  have hatomS : ∀ x, x ≤ 2 * A → x ≤ (2 ^ (2 * A)) ^ 1 := fun x hx => by
    rw [pow_one]
    exact hx.trans Nat.lt_two_pow_self.le
  have hS2 : 2 ≤ 2 ^ (2 * A) := by
    have := hatomS 2 (by omega)
    rwa [pow_one] at this
  have hS1 : 1 ≤ 2 ^ (2 * A) := by omega
  have h24 := hatomS (2 * d + 4) (by omega)
  have hpowS := le_pow_pow' (n := k + 1) hS1 h24 (by omega : k + 1 ≤ A)
  have h1S : 1 ≤ (2 ^ (2 * A)) ^ 0 := by simp
  have hDS := le_pow_add' hS2 (le_pow_add' hS2 (le_pow_mul' hpowS (le_pow_mul'
    (hatomS (2 * d) (by omega)) (le_pow_add' hS2 h1S (le_pow_mul' (hatomS (k + 1) (by omega))
      h24)))) hpowS) h1S
  -- second base: `U = 2 ^ (A ^ 4)`
  have hSU : (2 ^ (2 * A)) ^ (1 * A + (1 + (0 + (1 + 1) + 1)) + 1 * A + 1 + 0 + 1) ≤
      (2 ^ (A ^ 4)) ^ 1 := by
    rw [← pow_mul, pow_one]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have h16 : 4 * 4 ≤ A * A := Nat.mul_le_mul hA4 hA4
    have : A ^ 4 = (A * A) * (A * A) := by ring
    rw [this]
    nlinarith
  have hD : curveEqnBound k d ≤ (2 ^ (A ^ 4)) ^ 1 := hDS.trans hSU
  have hU2 : 2 ≤ 2 ^ (A ^ 4) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (A ^ 4) := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow _ _ (by omega))
  have hU1 : 1 ≤ 2 ^ (A ^ 4) := by omega
  have hatom : ∀ x, x ≤ 2 * A → x ≤ (2 ^ (A ^ 4)) ^ 1 := fun x hx => by
    refine (hatomS x hx).trans ?_
    rw [pow_one, pow_one]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have h16 : 4 * 4 ≤ A * A := Nat.mul_le_mul hA4 hA4
    have : A ^ 4 = (A * A) * (A * A) := by ring
    rw [this]
    nlinarith
  have h1U : 1 ≤ (2 ^ (A ^ 4)) ^ 0 := by simp
  set D := curveEqnBound k d
  set U := 2 ^ (A ^ 4)
  -- the band count
  have hband : (∑ j : Fin (k + 1 + 1 + 1), (1 + 1) ^ j.val * ((2 * d + 4) * (j.val + 1)) ^ (k + 1
    + 1))
      ≤ U ^ (3 * A + 1) := by
    have hterm : ∀ j : Fin (k + 1 + 1 + 1),
        (1 + 1) ^ j.val * ((2 * d + 4) * (j.val + 1)) ^ (k + 1 + 1) ≤ U ^ (1 * A + (1 + 1) * A) :=
      fun j => by
        have hj := j.isLt
        exact le_pow_mul' (le_pow_pow' hU1 (hatom 2 (by omega)) (by omega))
          (le_pow_pow' hU1 (le_pow_mul' (hatom _ (by omega)) (hatom _ (by omega))) (by omega))
    refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => hterm j).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact le_pow_mono' hU1 (le_pow_mul' (hatom _ (by omega)) le_rfl) (by omega)
  have hDD := le_pow_add' hU2 hD hD
  have hcut : (k + 1) * branchCutBound D ≤ U ^ 20 := by
    unfold branchCutBound
    refine le_pow_mono' hU1 (le_pow_mul' (hatom _ (by omega)) (le_pow_add' hU2 (le_pow_mul'
      (le_pow_mul' hDD (le_pow_add' hU2 (le_pow_add' hU2 h1U hDD) hDD))
      (le_pow_add' hU2 hD (le_pow_mul' hDD hD))) hD)) (by omega)
  have hDk : D ^ (k + 1) ≤ U ^ (1 * A) := le_pow_pow' hU1 hD (by omega)
  have hd : d ≤ U ^ 1 := hatom d (by omega)
  have hk : k + 1 ≤ U ^ 1 := hatom (k + 1) (by omega)
  have helim : elimBound k d D ≤ U ^ (2 * A + 30) := by
    unfold elimBound
    refine le_pow_mono' hU1 (le_pow_add' hU2 (le_pow_mul' hDk (le_pow_add' hU2
      (le_pow_add' hU2 hd (le_pow_mul' hk (le_pow_mul' hd hD)))
      (le_pow_mul' (le_pow_add' hU2 hD (le_pow_mul' hD hD)) (le_pow_add' hU2 hd (le_pow_mul' hk
        hD)))))
      (le_pow_mul' hDk (le_pow_mul' hk (le_pow_mul' hd hD)))) (by omega)
  have hH : curveHeightBound k d ≤ U ^ (20 * A) := by
    unfold curveHeightBound
    refine le_pow_mono' hU1 (le_pow_add' hU2 (le_pow_add' hU2 (le_pow_add' hU2 hband hcut) helim)
      (hatom 2 (by omega))) (by omega)
  have hC : curveCountBound k d ≤ U ^ (41 * A) := by
    unfold curveCountBound
    exact le_pow_mono' hU1 (le_pow_mul' (le_pow_mul' hH hH) hDk) (by omega)
  exact ⟨le_two_pow_of_le_pow hA4 hD (by omega), le_two_pow_of_le_pow hA4 hH (by omega),
    le_two_pow_of_le_pow hA4 hC (by omega)⟩

/-- The height bound of the line case is absorbed by `roadmapPathBound n d 8` for every `n`. -/
theorem lineBound_le (n d : ℕ) : 11 * d + 20 ≤ roadmapPathBound n d 8 := by
  unfold roadmapPathBound
  set A := max 2 d * max 2 n
  have ha2 : 2 ≤ max 2 d := le_max_left _ _
  have hda : d ≤ max 2 d := le_max_right _ _
  have hAa : max 2 d * 2 ≤ A := Nat.mul_le_mul_left _ (le_max_left _ _)
  have hA4 : 4 ≤ A := by omega
  have h1 : 11 * d + 20 ≤ 16 * A := by omega
  have h2 : 16 * A ≤ A ^ 8 := by
    have h16 : 4 ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left hA4 2
    calc 16 * A = 4 ^ 2 * A ^ 1 := by ring
      _ ≤ A ^ 2 * A ^ 6 := Nat.mul_le_mul h16 (Nat.pow_le_pow_right (by omega) (by omega))
      _ = A ^ 8 := by ring
  exact (h1.trans h2).trans Nat.lt_two_pow_self.le

end RealAlgebraicSets.RoadmapProof
