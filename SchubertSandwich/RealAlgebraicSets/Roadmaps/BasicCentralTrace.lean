import SchubertSandwich.RealAlgebraicSets.Roadmaps.ExtraCoefficientBlock
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedCentralBand

/-! # Central clipping with arbitrary real-closed-field coefficients -/

namespace RealAlgebraicSets

open Set MvPolynomial PolynomialSystems OrderedPolynomialFormula

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n E I : ℕ}

/-- The basic closed set cut out by equalities and weak inequalities. -/
def basicPolynomialPoints (P : Fin E → MvPolynomial (Fin n) K)
    (Q : Fin I → MvPolynomial (Fin n) K) : Set (Fin n → K) :=
  {x | (∀ i, eval x (P i) = 0) ∧ (∀ j, 0 ≤ eval x (Q j))}

/-- Surjectivity of the height and active constraint differentials. -/
def BasicRegularPoint (P : Fin E → MvPolynomial (Fin n) K)
    (Q : Fin I → MvPolynomial (Fin n) K) (G : MvPolynomial (Fin n) K) (x : Fin n → K) : Prop :=
  ∀ (t : K) (a : Fin E → K) (b : Fin I → K), ∃ v : Fin n → K,
    (∑ j, eval x (pderiv j G) * v j) = t ∧
      (∀ i, (∑ j, eval x (pderiv j (P i)) * v j) = a i) ∧
      ∀ i, eval x (Q i) = 0 → (∑ j, eval x (pderiv j (Q i)) * v j) = b i

variable [IsRealClosed K]

/-- Over a real closed field, the central part of a component is
definably connected if both outer bands are regular. -/
theorem isDefinablyConnected_basic_central_trace
    (hK : HasQuadraticFactors K) (f : ℝ →+* K) (hf : StrictMono f)
    (P : Fin E → MvPolynomial (Fin n) K) (Q : Fin I → MvPolynomial (Fin n) K)
    (G : MvPolynomial (Fin n) K) {a l u b : K} (horder : a ≤ l ∧ l < u ∧ u ≤ b)
    (hbound : ∃ R > 0, ∀ x ∈ basicPolynomialPoints P Q, ∀ i, |x i| < R)
    (hleft : a < l → ∀ x ∈ basicPolynomialPoints P Q, eval x G ∈ Icc a l →
      BasicRegularPoint P Q G x)
    (hright : u < b → ∀ x ∈ basicPolynomialPoints P Q, eval x G ∈ Icc u b →
      BasicRegularPoint P Q G x)
    (C : PolynomiallyDefinableSet K n)
    (hC : IsDefinableComponent {x ∈ basicPolynomialPoints P Q | eval x G ∈ Icc a b} C.points) :
    IsDefinablyConnected (C.points ∩ {x ∈ basicPolynomialPoints P Q | eval x G ∈ Icc l u}) := by
  let V : Fin (E + I + 1) → MvPolynomial (Fin n) K := Fin.cons G (Fin.append P Q)
  obtain ⟨m, c, W, hW⟩ := exists_integer_coefficient_block V
  let c' := prependVector c 4 (![a, l, u, b] : Fin 4 → K)
  let g := extendCoefficientBlock (r := 4) (W 0)
  let p (i : Fin E) := extendCoefficientBlock (r := 4) (W (Fin.castAdd I i).succ)
  let q (i : Fin I) := extendCoefficientBlock (r := 4) (W (Fin.natAdd E i).succ)
  let cut (i : Fin 4) : MvPolynomial (Fin (m + 4)) ℤ := X (prependedIndex m 4 i)
  have hG : specializeCoefficientBlock c' g = G :=
    (specialize_extendCoefficientBlock _ _ _).trans (hW 0)
  have hP (i : Fin E) : specializeCoefficientBlock c' (p i) = P i :=
    (specialize_extendCoefficientBlock _ _ _).trans (by simpa [V] using hW (Fin.castAdd I i).succ)
  have hQ (i : Fin I) : specializeCoefficientBlock c' (q i) = Q i :=
    (specialize_extendCoefficientBlock _ _ _).trans (by simpa [V] using hW (Fin.natAdd E i).succ)
  have hcut (j : Fin 4) : eval₂Hom (Int.castRingHom K) c' (cut j) = (![a, l, u, b] : Fin 4 →
    K) j := by
    simp only [cut, eval₂Hom_X', c', prependVector_prependedIndex]
  have hbasic (x : Fin n → K) :
      (basicPolynomialFormula p q).holds (prependVector c' n x) ↔ x ∈ basicPolynomialPoints P
        Q := by
    rw [holds_basicPolynomialFormula]
    simp only [← eval_specializeCoefficientBlock, hP, hQ, basicPolynomialPoints, mem_ofPred_eq]
  have hreg (x : Fin n → K) :
      (regularActivePolynomialFormula p q g).holds (prependVector c' n x) ↔ BasicRegularPoint P Q G
        x := by
    rw [holds_regularActivePolynomialFormula]
    simp only [polynomialDirectionalValue, ← eval_specializeCoefficientBlock,
      specializeCoefficientBlock_pderiv,
      hG, hP, hQ, BasicRegularPoint]
  have hband (x : Fin n → K) (s t : Fin 4) :
      (polynomialClosedBandFormula p q g (cut s) (cut t)).holds (prependVector c' n x) ↔
      x ∈ basicPolynomialPoints P Q ∧ eval x G ∈ Icc ((![a, l, u, b] : Fin 4 → K) s)
        ((![a, l, u, b] : Fin 4 → K) t) := by
    rw [holds_polynomialClosedBandFormula, hbasic, ← eval_specializeCoefficientBlock c' x g, hG,
      hcut, hcut]
  have hbound' : (basicPolynomialFormula p q).boxBounded.holds c' := by
    rw [holds_boxBounded]
    simpa only [hbasic] using hbound
  have horder' : eval₂Hom (Int.castRingHom K) c' (cut 0) ≤ eval₂Hom (Int.castRingHom K) c' (cut 1) ∧
      eval₂Hom (Int.castRingHom K) c' (cut 1) < eval₂Hom (Int.castRingHom K) c' (cut 2) ∧
      eval₂Hom (Int.castRingHom K) c' (cut 2) ≤ eval₂Hom (Int.castRingHom K) c' (cut 3) := by
    simpa only [hcut, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons] using horder
  have hleft' : eval₂Hom (Int.castRingHom K) c' (cut 0) < eval₂Hom (Int.castRingHom K) c' (cut 1) →
      (polynomialClosedBandRegularity p q g (cut 0) (cut 1)).holds c' := by
    rw [hcut, hcut, holds_polynomialClosedBandRegularity]
    exact fun h x hx => (hreg x).mpr (hleft h x ((hband x 0 1).mp hx).1 ((hband x 0 1).mp hx).2)
  have hright' : eval₂Hom (Int.castRingHom K) c' (cut 2) < eval₂Hom (Int.castRingHom K) c' (cut 3) →
      (polynomialClosedBandRegularity p q g (cut 2) (cut 3)).holds c' := by
    rw [hcut, hcut, holds_polynomialClosedBandRegularity]
    exact fun h x hx => (hreg x).mpr (hright h x ((hband x 2 3).mp hx).1 ((hband x 2 3).mp hx).2)
  have hC' : IsDefinableComponent
      {x : Fin n → K | (polynomialClosedBandFormula p q g (cut 0) (cut 3)).holds (prependVector c' n
        x)} C.points := by
    simpa only [hband, Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons] using hC
  simpa only [hband, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons,
    Matrix.tail_cons] using centralTrace_isDefinablyConnected hK f hf p q g
    (cut 0) (cut 1) (cut 2) (cut 3) c' horder' hbound' hleft' hright' C hC'

end RealAlgebraicSets
