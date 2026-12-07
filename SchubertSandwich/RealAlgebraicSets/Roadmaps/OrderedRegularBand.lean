import SchubertSandwich.RealAlgebraicSets.Roadmaps.PolynomialActiveRank
import SchubertSandwich.RealAlgebraicSets.Roadmaps.RealSublevelComponentCompatibility
import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableClosedBounds
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmUniversalTransfer

/-! # Regular sublevels over an ordered real closed extension -/

namespace RealAlgebraicSets

open Set MvPolynomial PolynomialSystems OrderedPolynomialFormula

variable {m n E I : ℕ}

/-- Equalities and weak polynomial inequalities in a fixed fiber. -/
noncomputable def basicPolynomialFormula
    (p : Fin E → MvPolynomial (Fin (m + n)) ℤ)
    (q : Fin I → MvPolynomial (Fin (m + n)) ℤ) : OrderedPolynomialFormula (m + n) :=
  .conj (allFin E fun i => .quantifierFree (.test .eq (p i)))
    (allFin I fun j => .quantifierFree (.test .ge (q j)))

/-- A basic polynomial description is evaluated as its list of signs. -/
theorem holds_basicPolynomialFormula {K : Type*} [Field K] [LinearOrder K]
    (p : Fin E → MvPolynomial (Fin (m + n)) ℤ) (q : Fin I → MvPolynomial (Fin (m + n)) ℤ)
    (x : Fin (m + n) → K) :
    (basicPolynomialFormula p q).holds x ↔
      (∀ i, eval₂Hom (Int.castRingHom K) x (p i) = 0) ∧
        ∀ j, 0 ≤ eval₂Hom (Int.castRingHom K) x (q j) := by
  simp only [basicPolynomialFormula, holds, holds_allFin, PolynomialSignTree.holds, signTestInField]
  rfl

private noncomputable def levelDifference
    (a : MvPolynomial (Fin m) ℤ) (g : MvPolynomial (Fin (m + n)) ℤ) :
    MvPolynomial (Fin (m + n)) ℤ :=
  rename (originalIndex m n) a - g

private theorem eval_levelDifference {K : Type*} [CommRing K]
    (a : MvPolynomial (Fin m) ℤ) (g : MvPolynomial (Fin (m + n)) ℤ)
    (c : Fin m → K) (x : Fin n → K) :
    eval₂Hom (Int.castRingHom K) (prependVector c n x) (levelDifference a g) =
      eval₂Hom (Int.castRingHom K) c a - eval₂Hom (Int.castRingHom K) (prependVector c n x) g := by
  rw [levelDifference, map_sub, eval₂Hom_rename]
  rw [show prependVector c n x ∘ originalIndex m n = c from funext fun i =>
    prependVector_originalIndex _ _ _ _]

/-- The basic polynomial set restricted to a closed sublevel. -/
noncomputable def polynomialSublevelFormula
    (p : Fin E → MvPolynomial (Fin (m + n)) ℤ)
    (q : Fin I → MvPolynomial (Fin (m + n)) ℤ) (g : MvPolynomial (Fin (m + n)) ℤ)
    (a : MvPolynomial (Fin m) ℤ) : OrderedPolynomialFormula (m + n) :=
  .conj (basicPolynomialFormula p q) (.quantifierFree (.test .ge (levelDifference a g)))

/-- The closed sublevel formula compares the height with the bound. -/
theorem holds_polynomialSublevelFormula {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K]
    (p : Fin E → MvPolynomial (Fin (m + n)) ℤ)
    (q : Fin I → MvPolynomial (Fin (m + n)) ℤ) (g : MvPolynomial (Fin (m + n)) ℤ)
    (a : MvPolynomial (Fin m) ℤ) (c : Fin m → K) (x : Fin n → K) :
    (polynomialSublevelFormula p q g a).holds (prependVector c n x) ↔
      (basicPolynomialFormula p q).holds (prependVector c n x) ∧
        eval₂Hom (Int.castRingHom K) (prependVector c n x) g ≤ eval₂Hom (Int.castRingHom K)
          c a := by
  change _ ∧ 0 ≤ eval₂Hom _ _ (levelDifference a g) ↔ _
  rw [eval_levelDifference, sub_nonneg]

private def impl {d : ℕ} (f g : OrderedPolynomialFormula d) : OrderedPolynomialFormula d :=
  .disj (.neg f) g

private theorem holds_impl {K : Type*} [Field K] [LinearOrder K] {d : ℕ}
    (f g : OrderedPolynomialFormula d) (x : Fin d → K) :
    (impl f g).holds x ↔ (f.holds x → g.holds x) := by
  classical
  change (¬f.holds x ∨ g.holds x) ↔ _
  tauto

/-- The active polynomial differentials have full rank throughout the
half-open band. -/
noncomputable def polynomialRegularBandFormula
    (p : Fin E → MvPolynomial (Fin (m + n)) ℤ)
    (q : Fin I → MvPolynomial (Fin (m + n)) ℤ) (g : MvPolynomial (Fin (m + n)) ℤ)
    (a b : MvPolynomial (Fin m) ℤ) : OrderedPolynomialFormula m :=
  .forallBlock n (impl (.conj (polynomialSublevelFormula p q g b)
    (.quantifierFree (.test .lt (levelDifference a g)))) (regularActivePolynomialFormula p q g))

private theorem holds_polynomialRegularBandFormula {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : Fin E → MvPolynomial (Fin (m + n)) ℤ)
    (q : Fin I → MvPolynomial (Fin (m + n)) ℤ) (g : MvPolynomial (Fin (m + n)) ℤ)
    (a b : MvPolynomial (Fin m) ℤ) (c : Fin m → K) :
    (polynomialRegularBandFormula p q g a b).holds c ↔
      ∀ x : Fin n → K, (basicPolynomialFormula p q).holds (prependVector c n x) →
        eval₂Hom (Int.castRingHom K) c a < eval₂Hom (Int.castRingHom K) (prependVector c n x) g →
        eval₂Hom (Int.castRingHom K) (prependVector c n x) g ≤ eval₂Hom (Int.castRingHom K) c b →
        (regularActivePolynomialFormula p q g).holds (prependVector c n x) := by
  simp only [polynomialRegularBandFormula, holds_forallBlock, holds_impl]
  apply forall_congr'
  intro x
  change ((polynomialSublevelFormula p q g b).holds (prependVector c n x) ∧
    eval₂Hom _ _ (levelDifference a g) < 0 → _) ↔ _
  rw [holds_polynomialSublevelFormula, eval_levelDifference, sub_neg]
  tauto

private noncomputable def levelOrder (a b : MvPolynomial (Fin m) ℤ) : OrderedPolynomialFormula m :=
  .quantifierFree (.test .gt (b - a))

private theorem holds_levelOrder {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b : MvPolynomial (Fin m) ℤ) (c : Fin m → K) :
    (levelOrder a b).holds c ↔ eval₂Hom (Int.castRingHom K) c a < eval₂Hom (Int.castRingHom K)
      c b := by
  change 0 < eval₂Hom _ _ (b - a) ↔ _
  rw [map_sub, sub_pos]

private theorem realPolynomialBand_compatibility
    (p : Fin E → MvPolynomial (Fin (m + n)) ℤ)
    (q : Fin I → MvPolynomial (Fin (m + n)) ℤ) (g : MvPolynomial (Fin (m + n)) ℤ)
    (a b : MvPolynomial (Fin m) ℤ) (c : Fin m → ℝ)
    (hab : (levelOrder a b).holds c)
    (hbounded : (basicPolynomialFormula p q).boxBounded.holds c)
    (hregular : (polynomialRegularBandFormula p q g a b).holds c) :
    (componentCompatibilityFormula
      (uniformDefinableConnectedCover.{0} (polynomialSublevelFormula p q g b))
      (uniformDefinableConnectedCover.{0} (polynomialSublevelFormula p q g a))).holds c := by
  let P (i : Fin E) (x : Fin n → ℝ) := eval x (specializeCoefficientBlock c (p i))
  let Q (j : Fin I) (x : Fin n → ℝ) := eval x (specializeCoefficientBlock c (q j))
  let G (x : Fin n → ℝ) := eval x (specializeCoefficientBlock c g)
  let a' := eval₂Hom (Int.castRingHom ℝ) c a
  let b' := eval₂Hom (Int.castRingHom ℝ) c b
  have hBase (x : Fin n → ℝ) : x ∈ basicClosedSet P Q ↔
      (basicPolynomialFormula p q).holds (prependVector c n x) := by
    rw [holds_basicPolynomialFormula]
    simp only [basicClosedSet, Set.mem_ofPred_eq, P, Q, eval_specializeCoefficientBlock]
  have hSub (f : MvPolynomial (Fin m) ℤ) : basicClosedSet P Q ∩ G ⁻¹' Iic (eval₂Hom
    (Int.castRingHom ℝ) c f) =
      {x : Fin n → ℝ | (polynomialSublevelFormula p q g f).holds (prependVector c n x)} := by
    ext x
    rw [Set.mem_ofPred_eq, holds_polynomialSublevelFormula, Set.mem_inter_iff, hBase,
      Set.mem_preimage, Set.mem_Iic, show G x = eval₂Hom (Int.castRingHom ℝ)
        (prependVector c n x) g from
        eval_specializeCoefficientBlock c x g]
  have hP (i : Fin E) : ContDiff ℝ 2 (P i) := contDiff_eval_mvPolynomial _
  have hQ (j : Fin I) : ContDiff ℝ 2 (Q j) := contDiff_eval_mvPolynomial _
  have hG : ContDiff ℝ 2 G := contDiff_eval_mvPolynomial _
  obtain ⟨R, hR, hBounds⟩ := (holds_boxBounded _ c).mp hbounded
  have hbox : basicClosedSet P Q ⊆ Icc (fun _ => -R) (fun _ => R) := by
    intro x hx
    exact ⟨fun i => (abs_lt.mp (hBounds x ((hBase x).mp hx) i)).1.le,
      fun i => (abs_lt.mp (hBounds x ((hBase x).mp hx) i)).2.le⟩
  have hcompact := isCompact_Icc.of_isClosed_subset (isClosed_basicClosedSet
    (fun i => (hP i).continuous) (fun j => (hQ j).continuous)) hbox
  have hreg (x : Fin n → ℝ) (hx : x ∈ basicClosedSet P Q ∩ G ⁻¹' Ioc a' b') :
      RegularActiveLevel P Q G x := by
    apply (regularActiveLevel_iff_polynomialFormula p q g c x).mpr
    have h := (holds_polynomialRegularBandFormula p q g a b c).mp hregular x ((hBase x).mp hx.1)
    have hGval : G x = eval₂Hom (Int.castRingHom ℝ) (prependVector c n x) g :=
      eval_specializeCoefficientBlock c x g
    rw [← hGval] at h
    exact h hx.2.1 hx.2.2
  exact holds_compatibility_of_regular_band _ _ c ((holds_levelOrder a b c).mp hab)
    hcompact hP hQ hG hreg (hSub b) (hSub a)

end RealAlgebraicSets
