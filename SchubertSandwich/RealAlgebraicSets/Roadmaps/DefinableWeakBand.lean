import SchubertSandwich.RealAlgebraicSets.Roadmaps.WeakPowerPerturbation
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmCoefficientParameters
import SchubertSandwich.PolynomialSystems.Roadmaps.AllSignAtoms

/-! # Describing weak bands with stable coefficient parameters -/

namespace RealAlgebraicSets

open Set PolynomialSystems MvPolynomial PolynomiallyDefinableSet

variable {K : Type} [Field K] {n I : ℕ}

/-- A weak polynomial band with optional enclosure slack admits a
single parameterization that specializes to the same tests in every
ordered coefficient field. -/
theorem exists_definable_weak_band_with_ball
    (p : Fin I → MvPolynomial (Fin n) K) (g : MvPolynomial (Fin n) K) (a b R slack : K) :
    ∃ A : PolynomiallyDefinableSet K n,
      ∀ (L : Type) [Field L] [LinearOrder L] [IsStrictOrderedRing L]
        (f : K →+* L) (x : Fin n → L), x ∈ (A.mapParameters f).points ↔
        (∀ i, 0 ≤ eval₂ f x (p i)) ∧ eval₂ f x g ∈ Icc (f a) (f b) ∧ (∑ i, x i ^ 2) + f slack ≤
          (f R) ^ 2 := by
  let extra : Fin 3 → MvPolynomial (Fin n) K := ![g - C a, C b - g, quadraticBallRow R - C slack]
  let q := Fin.append p extra
  obtain ⟨A, hA⟩ := exists_parameterized_signFormula q (fun _ => .ge) (SignFormula.conjunctionAll
    (I + 3))
  refine ⟨A, fun L _ _ _ f x => ?_⟩
  rw [hA, SignFormula.conjunctionAll_holds]
  have hsplit : (∀ i, signTestInField .ge (eval₂ f x (q i))) ↔
      (∀ i, 0 ≤ eval₂ f x (p i)) ∧ ∀ j, 0 ≤ eval₂ f x (extra j) := by
    constructor
    · intro h
      exact ⟨fun i => by simpa [q, signTestInField] using h (Fin.castAdd 3 i),
        fun j => by simpa [q, signTestInField] using h (Fin.natAdd I j)⟩
    · rintro ⟨hp, he⟩
      apply Fin.addCases
      · intro i
        simpa [q, signTestInField] using hp i
      · intro j
        simpa [q, signTestInField] using he j
  rw [hsplit]
  apply and_congr_right
  intro _
  have hball : eval₂ f x (quadraticBallRow R) = (f R) ^ 2 - ∑ i, x i ^ 2 := by
    rw [eval₂_eq_eval_map]
    have he : (MvPolynomial.map f) (quadraticBallRow (n := n) R) = quadraticBallRow (f R) := by
      simp [quadraticBallRow, weightedPowerPolynomial]
    rw [he, eval_quadraticBallRow]
  have hthree (T : Fin 3 → Prop) : (∀ j, T j) ↔ T 0 ∧ T 1 ∧ T 2 := by
    refine ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h j => ?_⟩
    refine Fin.cases h.1 (fun j => ?_) j
    refine Fin.cases h.2.1 (fun j => ?_) j
    exact Fin.cases h.2.2 (fun j => Fin.elim0 j) j
  simp only [hthree, extra,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons,
    eval₂_sub, eval₂_C, hball, sub_nonneg, mem_Icc]
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, by linarith [h.2.2]⟩,
    fun h => ⟨h.1.1, h.1.2, by linarith [h.2]⟩⟩

end RealAlgebraicSets
