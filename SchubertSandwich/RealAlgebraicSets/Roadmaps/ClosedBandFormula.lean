import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedRegularBand

/-! # Polynomial descriptions of closed bands and level sets -/

namespace RealAlgebraicSets

open Set MvPolynomial PolynomialSystems OrderedPolynomialFormula

variable {m n E I : ℕ}

private noncomputable def heightTest (g : MvPolynomial (Fin (m + n)) ℤ)
    (a : MvPolynomial (Fin m) ℤ) (sign : SignTest) : OrderedPolynomialFormula (m + n) :=
  .quantifierFree (.test sign (g - MvPolynomial.rename (originalIndex m n) a))

private theorem holds_heightTest {K : Type*} [Field K] [LinearOrder K]
    (g : MvPolynomial (Fin (m + n)) ℤ) (a : MvPolynomial (Fin m) ℤ) (sign : SignTest)
    (c : Fin m → K) (x : Fin n → K) :
    (heightTest g a sign).holds (prependVector c n x) ↔
      signTestInField sign (eval₂Hom (Int.castRingHom K) (prependVector c n x) g -
        eval₂Hom (Int.castRingHom K) c a) := by
  change signTestInField _ (eval₂Hom _ _ (g - MvPolynomial.rename (originalIndex m n) a)) ↔ _
  rw [map_sub, eval₂Hom_rename, show prependVector c n x ∘ originalIndex m n = c from
    funext fun _ => prependVector_originalIndex _ _ _ _]

/-- The basic polynomial set restricted to a closed interval of heights. -/
noncomputable def polynomialClosedBandFormula
    (p : Fin E → MvPolynomial (Fin (m + n)) ℤ) (q : Fin I → MvPolynomial (Fin (m + n)) ℤ)
    (g : MvPolynomial (Fin (m + n)) ℤ) (a b : MvPolynomial (Fin m) ℤ) :
    OrderedPolynomialFormula (m + n) :=
  (basicPolynomialFormula p q).conj ((heightTest g a .ge).conj (heightTest g b .le))

/-- Evaluation of the closed band imposes the two non-strict height
inequalities. -/
theorem holds_polynomialClosedBandFormula {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : Fin E → MvPolynomial (Fin (m + n)) ℤ) (q : Fin I → MvPolynomial (Fin (m + n)) ℤ)
    (g : MvPolynomial (Fin (m + n)) ℤ) (a b : MvPolynomial (Fin m) ℤ)
    (c : Fin m → K) (x : Fin n → K) :
    (polynomialClosedBandFormula p q g a b).holds (prependVector c n x) ↔
      (basicPolynomialFormula p q).holds (prependVector c n x) ∧
        eval₂Hom (Int.castRingHom K) (prependVector c n x) g ∈ Icc
          (eval₂Hom (Int.castRingHom K) c a) (eval₂Hom (Int.castRingHom K) c b) := by
  simp only [polynomialClosedBandFormula, holds, holds_heightTest, signTestInField,
    sub_nonneg, sub_nonpos, Set.mem_Icc]

/-- One level of the height function in the basic polynomial set. -/
noncomputable def polynomialLevelFormula
    (p : Fin E → MvPolynomial (Fin (m + n)) ℤ) (q : Fin I → MvPolynomial (Fin (m + n)) ℤ)
    (g : MvPolynomial (Fin (m + n)) ℤ) (a : MvPolynomial (Fin m) ℤ) :
    OrderedPolynomialFormula (m + n) :=
  (basicPolynomialFormula p q).conj (heightTest g a .eq)

/-- Evaluation of a level formula imposes equality of the height. -/
theorem holds_polynomialLevelFormula {K : Type*} [Field K] [LinearOrder K]
    (p : Fin E → MvPolynomial (Fin (m + n)) ℤ) (q : Fin I → MvPolynomial (Fin (m + n)) ℤ)
    (g : MvPolynomial (Fin (m + n)) ℤ) (a : MvPolynomial (Fin m) ℤ) (c : Fin m → K)
      (x : Fin n → K) :
    (polynomialLevelFormula p q g a).holds (prependVector c n x) ↔
      (basicPolynomialFormula p q).holds (prependVector c n x) ∧
        eval₂Hom (Int.castRingHom K) (prependVector c n x) g = eval₂Hom (Int.castRingHom K)
          c a := by
  simp only [polynomialLevelFormula, holds, holds_heightTest, signTestInField, sub_eq_zero]

/-- Active regularity throughout a closed band. -/
noncomputable def polynomialClosedBandRegularity
    (p : Fin E → MvPolynomial (Fin (m + n)) ℤ) (q : Fin I → MvPolynomial (Fin (m + n)) ℤ)
    (g : MvPolynomial (Fin (m + n)) ℤ) (a b : MvPolynomial (Fin m) ℤ) :
    OrderedPolynomialFormula m :=
  .forallBlock n ((polynomialClosedBandFormula p q g a b).neg.disj (regularActivePolynomialFormula
    p q g))

/-- The regularity sentence tests the active rank at every point in the
band. -/
theorem holds_polynomialClosedBandRegularity {K : Type*} [Field K] [LinearOrder K]
    (p : Fin E → MvPolynomial (Fin (m + n)) ℤ) (q : Fin I → MvPolynomial (Fin (m + n)) ℤ)
    (g : MvPolynomial (Fin (m + n)) ℤ) (a b : MvPolynomial (Fin m) ℤ) (c : Fin m → K) :
    (polynomialClosedBandRegularity p q g a b).holds c ↔
      ∀ x : Fin n → K, (polynomialClosedBandFormula p q g a b).holds (prependVector c n x) →
        (regularActivePolynomialFormula p q g).holds (prependVector c n x) := by
  classical
  simp only [polynomialClosedBandRegularity, holds_forallBlock, holds]
  refine forall_congr' fun x => ⟨fun h hx => h.resolve_left (fun hn => hn hx), fun h => ?_⟩
  by_cases hx : (polynomialClosedBandFormula p q g a b).holds (prependVector c n x)
  · exact Or.inr (h hx)
  · exact Or.inl hx

/-- The marked level lies between the two closed cutoffs. -/
noncomputable def closedBandMarkedHeight (a b h : MvPolynomial (Fin m) ℤ) : OrderedPolynomialFormula
    m :=
  .quantifierFree (.conj (.test .ge (h - a)) (.test .ge (b - h)))

/-- The marked-height formula is the scalar closed interval test. -/
theorem holds_closedBandMarkedHeight {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b h : MvPolynomial (Fin m) ℤ) (c : Fin m → K) :
    (closedBandMarkedHeight a b h).holds c ↔
      eval₂Hom (Int.castRingHom K) c h ∈ Icc (eval₂Hom (Int.castRingHom K) c a)
        (eval₂Hom (Int.castRingHom K) c b) := by
  change 0 ≤ eval₂Hom _ _ (h - a) ∧ 0 ≤ eval₂Hom _ _ (b - h) ↔ _
  rw [map_sub, map_sub, sub_nonneg, sub_nonneg]
  rfl

end RealAlgebraicSets
