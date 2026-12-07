import SchubertSandwich.RealAlgebraicSets.Roadmaps.WeakActiveCriticalHeights
import SchubertSandwich.RealAlgebraicSets.Roadmaps.WeakPowerPerturbation
import SchubertSandwich.PolynomialSystems.Roadmaps.PositiveGoodRank
import SchubertSandwich.RealAlgebraicSets.Roadmaps.PseudoCriticalHeightLimits

/-! # A bounded deformation with finitely many exceptional heights -/

namespace RealAlgebraicSets

open Set Matrix MvPolynomial PolynomialSystems

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] {n I : ℕ}

omit [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] in
private theorem degree_map_le {L : Type*} [Field L] (f : K →+* L) (p : MvPolynomial (Fin n) K) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset _ _)

omit [IsRealClosed K] in
/-- A basic closed set given by weak polynomial tests can be enlarged
by an infinitesimal positive power perturbation, with an extra row
giving a uniform old-field box bound. -/
theorem exists_bounded_weak_deformation
    (p : Fin I → MvPolynomial (Fin n) K) (g : MvPolynomial (Fin n) K)
    {d : ℕ} (hd : 2 < d) (heven : Even d)
    (hp : ∀ i, (p i).totalDegree < d) (hg : g.totalDegree < d) {R : K} (hR : 0 < R) :
    let L := InfinitesimalField K
    let f := infinitesimalFieldConstant K
    ∃ (Q : Fin (I + 1) → MvPolynomial (Fin n) L) (G : MvPolynomial (Fin n) L) (η : L),
      0 < η ∧ InfinitesimalOver f η ∧
      let D := basicPolynomialPoints (Fin.elim0 : Fin 0 → MvPolynomial (Fin n) L) Q
      (∀ z ∈ D, ∀ i, |z i| ≤ f R) ∧
      (∀ z, (∀ i, |z i| ≤ f R) → (∀ i, 0 ≤ eval₂ f z (p i)) →
        (∑ j, z j ^ 2) + 1 ≤ f R ^ 2 → z ∈ D) ∧
      (∀ z ∈ D, ∀ i, -η ≤ eval₂ f z (p i)) ∧
      (∀ z ∈ D, |eval z G - eval₂ f z g| ≤ η) ∧
      ∃ C : Set L, C.Finite ∧ C.ncard ≤ ∑ r : Fin (n + 1), (I + 1) ^ r.val * (d * (r.val + 1)) ^ n ∧
        ∀ x ∈ D, ¬BasicRegularPoint (Fin.elim0 : Fin 0 → MvPolynomial (Fin n) L) Q G x → eval x G ∈
          C := by
  dsimp only
  let L := InfinitesimalField K
  let f := infinitesimalFieldConstant K
  let hf := infinitesimalFieldConstant_strictMono K
  let γ : L := (boundedInfinitesimalParameter K).val
  have hγ : 0 < γ := boundedInfinitesimalParameter_pos K
  have hγsmall : InfinitesimalOver f γ := boundedParameter_infinitesimalOver K
  obtain ⟨B, hB, hBpos⟩ := exists_goodRank_positive_le_one
    (K := L) (α := Option (Fin (I + 1))) (β := Fin n)
  let U : Option (Fin (I + 1)) → MvPolynomial (Fin n) L :=
    fun i => i.elim (MvPolynomial.map f g) (Fin.cons (quadraticBallRow (f R)) (fun j =>
      MvPolynomial.map f (p j)))
  let scale (i : Option (Fin (I + 1))) : L := i.elim γ (Fin.cons (-γ) fun _ => γ)
  let T (i : Option (Fin (I + 1))) := weakPowerPerturbation (U i) (scale i) (B i) d
  let Q (i : Fin (I + 1)) := T (some i)
  let G := T none
  let D := basicPolynomialPoints (Fin.elim0 : Fin 0 → MvPolynomial (Fin n) L) Q
  let M : K := 1 + (n : K) * R ^ d
  let η := γ * f M
  have hM : 0 < M := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Nat.cast_nonneg n)
    (pow_nonneg hR.le _))
  have hη : 0 < η := mul_pos hγ (by simpa only [map_zero] using hf hM)
  have hηsmall : InfinitesimalOver f η := hγsmall.mul_bounded hf (BoundedOver.map hf M)
  have hηone : η < 1 := by simpa only [abs_of_pos hη, map_one] using hηsmall 1 one_pos
  have hevalHeight (z : Fin n → L) : eval z G = eval₂ f z g + γ * eval z (positivePowerPenalty
    (B none) d) := by
    change eval z (weakPowerPerturbation (MvPolynomial.map f g) γ (B none) d) = _
    rw [weakPowerPerturbation, map_add, map_mul, eval_C, eval_map]
  have hevalRow (z : Fin n → L) (i : Fin I) : eval z (Q i.succ) =
      eval₂ f z (p i) + γ * eval z (positivePowerPenalty (B (some i.succ)) d) := by
    change eval z (weakPowerPerturbation (MvPolynomial.map f (p i)) γ (B (some i.succ)) d) = _
    rw [weakPowerPerturbation, map_add, map_mul, eval_C, eval_map]
  have hevalBall (z : Fin n → L) : eval z (Q 0) = f R ^ 2 - (∑ j, z j ^ 2) -
      γ * eval z (positivePowerPenalty (B (some 0)) d) := by
    change eval z (weakPowerPerturbation (quadraticBallRow (f R)) (-γ) (B (some 0)) d) = _
    rw [weakPowerPerturbation, map_add, map_mul, eval_C, eval_quadraticBallRow, neg_mul]
    exact (sub_eq_add_neg _ _).symm
  have hpenpos (z : Fin n → L) (i : Option (Fin (I + 1))) :
      0 ≤ γ * eval z (positivePowerPenalty (B i) d) :=
    (mul_pos hγ (eval_positivePowerPenalty_pos heven (fun j => (hBpos i j).1.le) z)).le
  have hpenle (z : Fin n → L) (hz : ∀ j, |z j| ≤ f R) (i : Option (Fin (I + 1))) :
      γ * eval z (positivePowerPenalty (B i) d) ≤ η := by
    apply mul_le_mul_of_nonneg_left _ hγ.le
    have h := eval_positivePowerPenalty_le heven (fun j => (hBpos i j).2) z hz
    simpa only [M, map_add, map_one, map_mul, map_natCast, map_pow] using h
  have hD (z : Fin n → L) : z ∈ D ↔ ∀ i, 0 ≤ eval z (Q i) := by
    refine ⟨fun h => h.2, fun h => ⟨fun i => Fin.elim0 i, h⟩⟩
  have hbox (z : Fin n → L) (hz : z ∈ D) : ∀ i, |z i| ≤ f R :=
    abs_le_of_weakPowerPerturbation_ball (by simpa only [map_zero] using hf.monotone hR.le) hγ.le
      heven (fun j => (hBpos (some 0) j).1.le) z ((hD z).mp hz 0)
  refine ⟨Q, G, η, hη, hηsmall, hbox, ?_, ?_, ?_, ?_⟩
  · intro z hz hrow hball
    apply (hD z).mpr
    refine Fin.cases ?_ (fun i => ?_)
    · rw [hevalBall]
      linarith [hpenle z hz (some 0)]
    · rw [hevalRow]
      exact add_nonneg (hrow i) (hpenpos z (some i.succ))
  · intro z hz i
    have he := (hD z).mp hz i.succ
    rw [hevalRow] at he
    linarith [hpenle z (hbox z hz) (some i.succ)]
  · intro z hz
    rw [hevalHeight, add_sub_cancel_left, abs_of_nonneg (hpenpos z none)]
    exact hpenle z (hbox z hz) none
  · have hU (i : Option (Fin (I + 1))) : (U i).totalDegree < d := by
      cases i with
      | none => exact (degree_map_le f g).trans_lt hg
      | some i =>
        refine Fin.cases (motive := fun i => (U (some i)).totalDegree < d) ?_ (fun j => ?_) i
        · exact (totalDegree_quadraticBallRow_le (f R)).trans_lt hd
        · exact (degree_map_le f (p j)).trans_lt (hp j)
    have hT (i : Option (Fin (I + 1))) : i.elim G Q = T i := by cases i <;> rfl
    let B' := Matrix.of fun i j => scale i * B i j
    have hscale (i : Option (Fin (I + 1))) : scale i ≠ 0 := by
      cases i with
      | none => exact hγ.ne'
      | some i =>
        exact Fin.cases (motive := fun i => scale (some i) ≠ 0) (neg_ne_zero.mpr hγ.ne') (fun _ =>
          hγ.ne') i
    obtain ⟨C, hC, hcard, hcrit⟩ := exists_finite_bad_weak_heights Q G B' (hasGoodRank_mul_rows hB
      scale hscale)
      (by omega : 0 < d)
      (fun i => (congrArg totalDegree (hT i)).trans_le (totalDegree_weakPowerPerturbation_le _ _ _
        (hU i).le))
      (fun i => (congrArg (homogeneousComponent d) (hT i)).trans
        (weakPowerPerturbation_homogeneousPart _ _ _ (hU i)))
    exact ⟨C, hC, hcard, fun x _ => hcrit x⟩

end RealAlgebraicSets
