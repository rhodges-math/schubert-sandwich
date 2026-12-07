import SchubertSandwich.RealAlgebraicSets.Roadmaps.RealRegularBoundary
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedRegularBand

/-! # Regular polynomial boundaries in real closed fields -/

namespace RealAlgebraicSets

open Set MvPolynomial PolynomialSystems OrderedPolynomialFormula

variable {m n E I : ℕ}

/-- A strict sublevel in a basic polynomial set. -/
noncomputable def polynomialStrictSublevelFormula
    (p : Fin E → MvPolynomial (Fin (m + n)) ℤ) (q : Fin I → MvPolynomial (Fin (m + n)) ℤ)
    (g : MvPolynomial (Fin (m + n)) ℤ) (a : MvPolynomial (Fin m) ℤ) :
    OrderedPolynomialFormula (m + n) :=
  let difference := rename (originalIndex m n) a - g
  (basicPolynomialFormula p q).conj (.quantifierFree (.test .gt difference))

/-- The formula compares the height with the cutoff by a strict
inequality. -/
theorem holds_polynomialStrictSublevelFormula {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K]
    (p : Fin E → MvPolynomial (Fin (m + n)) ℤ) (q : Fin I → MvPolynomial (Fin (m + n)) ℤ)
    (g : MvPolynomial (Fin (m + n)) ℤ) (a : MvPolynomial (Fin m) ℤ)
    (c : Fin m → K) (x : Fin n → K) :
    (polynomialStrictSublevelFormula p q g a).holds (prependVector c n x) ↔
      (basicPolynomialFormula p q).holds (prependVector c n x) ∧
        eval₂Hom (Int.castRingHom K) (prependVector c n x) g < eval₂Hom (Int.castRingHom K)
          c a := by
  change _ ∧ 0 < eval₂Hom _ _ (rename (originalIndex m n) a - g) ↔ _
  rw [map_sub, eval₂Hom_rename, show prependVector c n x ∘ originalIndex m n = c from
    funext fun i => prependVector_originalIndex _ _ _ _, sub_pos]

/-- The active differentials are independent at a point in the basic
set on the designated level. -/
noncomputable def polynomialRegularBoundaryFormula
    (p : Fin E → MvPolynomial (Fin (m + n)) ℤ) (q : Fin I → MvPolynomial (Fin (m + n)) ℤ)
    (g : MvPolynomial (Fin (m + n)) ℤ) (a : MvPolynomial (Fin m) ℤ) :
    OrderedPolynomialFormula (m + n) :=
  let difference := rename (originalIndex m n) a - g
  (basicPolynomialFormula p q).conj ((quantifierFree (.test .eq difference)).conj
    (regularActivePolynomialFormula p q g))

/-- Evaluation of the boundary condition gives membership, exact height
and the active polynomial rank test. -/
theorem holds_polynomialRegularBoundaryFormula {K : Type*} [Field K] [LinearOrder K]
    (p : Fin E → MvPolynomial (Fin (m + n)) ℤ) (q : Fin I → MvPolynomial (Fin (m + n)) ℤ)
    (g : MvPolynomial (Fin (m + n)) ℤ) (a : MvPolynomial (Fin m) ℤ)
    (c : Fin m → K) (x : Fin n → K) :
    (polynomialRegularBoundaryFormula p q g a).holds (prependVector c n x) ↔
      (basicPolynomialFormula p q).holds (prependVector c n x) ∧
        eval₂Hom (Int.castRingHom K) (prependVector c n x) g = eval₂Hom (Int.castRingHom K) c a ∧
        (regularActivePolynomialFormula p q g).holds (prependVector c n x) := by
  change _ ∧ eval₂Hom _ _ (rename (originalIndex m n) a - g) = 0 ∧ _ ↔ _
  rw [map_sub, eval₂Hom_rename, show prependVector c n x ∘ originalIndex m n = c from
    funext fun i => prependVector_originalIndex _ _ _ _, sub_eq_zero]
  exact and_congr Iff.rfl (and_congr ⟨Eq.symm, Eq.symm⟩ Iff.rfl)

private theorem realPolynomialRegularBoundary
    (p : Fin E → MvPolynomial (Fin (m + n)) ℤ) (q : Fin I → MvPolynomial (Fin (m + n)) ℤ)
    (g : MvPolynomial (Fin (m + n)) ℤ) (a : MvPolynomial (Fin m) ℤ)
    (c : Fin m → ℝ) (x : Fin n → ℝ)
    (hreg : (polynomialRegularBoundaryFormula p q g a).holds (prependVector c n x)) :
    (componentApproachFormula (uniformDefinableConnectedCover.{0} (polynomialSublevelFormula p
      q g a))
      (polynomialStrictSublevelFormula p q g a)).holds (prependVector c n x) ∧
      (componentNeighborhoodFormula (uniformDefinableConnectedCover.{0}
        (polynomialStrictSublevelFormula p q g a))).holds (prependVector c n x) := by
  let P (i : Fin E) (y : Fin n → ℝ) := eval y (specializeCoefficientBlock c (p i))
  let Q (j : Fin I) (y : Fin n → ℝ) := eval y (specializeCoefficientBlock c (q j))
  let G (y : Fin n → ℝ) := eval y (specializeCoefficientBlock c g)
  obtain ⟨hx, hxG, hxrank⟩ := (holds_polynomialRegularBoundaryFormula p q g a c x).mp hreg
  have hInt (y : Fin n → ℝ) : (basicPolynomialFormula p q).holds (prependVector c n y) ↔
      (∀ i, P i y = 0) ∧ (∀ j, 0 ≤ Q j y) := by
    rw [holds_basicPolynomialFormula]
    simp only [P, Q, eval_specializeCoefficientBlock]
  have hHeight (y : Fin n → ℝ) : G y = eval₂Hom (Int.castRingHom ℝ) (prependVector c n y) g :=
    eval_specializeCoefficientBlock c y g
  apply real_regularBoundary_conclusions _ _ (p := P) (q := Q) (G := G)
    (fun _ => contDiff_eval_mvPolynomial _) (fun _ => contDiff_eval_mvPolynomial _)
    (contDiff_eval_mvPolynomial _) c x ((hInt x).mp hx).1 ((hInt x).mp hx).2
    ((regularActiveLevel_iff_polynomialFormula p q g c x).mpr hxrank)
  · intro y
    rw [holds_polynomialSublevelFormula, hInt, hHeight, hHeight, hxG, and_assoc]
  · intro y
    rw [holds_polynomialStrictSublevelFormula, hInt, hHeight, hHeight, hxG, and_assoc]

/-- A regular boundary point over an ordered real closed extension is
approached by strict points of its upper component and has at most one
local strict component. -/
theorem polynomialRegularBoundary_conclusions
    {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
    (hK : HasQuadraticFactors K) (f : ℝ →+* K) (hf : StrictMono f)
    (p : Fin E → MvPolynomial (Fin (m + n)) ℤ) (q : Fin I → MvPolynomial (Fin (m + n)) ℤ)
    (g : MvPolynomial (Fin (m + n)) ℤ) (a : MvPolynomial (Fin m) ℤ)
    (c : Fin m → K) (x : Fin n → K)
    (hreg : (polynomialRegularBoundaryFormula p q g a).holds (prependVector c n x)) :
    (componentApproachFormula (uniformDefinableConnectedCover.{0} (polynomialSublevelFormula p
      q g a))
      (polynomialStrictSublevelFormula p q g a)).holds (prependVector c n x) ∧
      (componentNeighborhoodFormula (uniformDefinableConnectedCover.{0}
        (polynomialStrictSublevelFormula p q g a))).holds (prependVector c n x) := by
  let : IsRealClosed ℝ := isRealClosed_real
  let P := polynomialRegularBoundaryFormula p q g a
  let U := uniformDefinableConnectedCover.{0} (polynomialSublevelFormula p q g a)
  let strict := polynomialStrictSublevelFormula p q g a
  let L := uniformDefinableConnectedCover.{0} strict
  let C := (componentApproachFormula U strict).conj (componentNeighborhoodFormula L)
  let sent : OrderedPolynomialFormula m := .forallBlock n (P.neg.disj C)
  have hR (c' : Fin m → ℝ) : sent.holds c' := by
    rw [show sent = .forallBlock n (P.neg.disj C) from rfl, holds_forallBlock]
    intro x'
    change ¬P.holds (prependVector c' n x') ∨ C.holds (prependVector c' n x')
    by_cases h : P.holds (prependVector c' n x')
    · exact Or.inr (realPolynomialRegularBoundary p q g a c' x' h)
    · exact Or.inl h
  have h := sent.forall_holds_along_embedding hasQuadraticFactors_real hK f hf hR c
  rw [show sent = .forallBlock n (P.neg.disj C) from rfl, holds_forallBlock] at h
  exact (show ¬P.holds (prependVector c n x) ∨ C.holds (prependVector c n x) from h x).resolve_left
    (fun hn => hn hreg)

end RealAlgebraicSets
