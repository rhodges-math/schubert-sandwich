import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Preprocess.Initial

/-! # The remaining checked preprocessing tags -/

namespace RelativizedClasses

open PolynomialSystems Polynomial

variable {R : Type*} [CommRing R] (f : R →+* ℝ) (p g : Polynomial R)
variable {e : ℕ} (key : SturmPreprocessKey e) (present : Fin 8 → Fin (2 ^ e) → Bool)

/-- Once the squarefree row specializes correctly, its degree check accepts precisely the true
squarefree degree. -/
theorem sturmPreprocessSquarefree_spec (h : SturmPreprocessColumnData f p g key present)
    (hp : p.map f ≠ 0) (hCap : (determinantSquarefreePart (p.map f)).natDegree < 2 ^ e)
    (hSF : let sf := sturmPreprocessSquarefree p key
      f sf.denominator ≠ 0 ∧ sf.specialize f = determinantSquarefreePart (p.map f)) :
    SturmHighestAccept (present 3) (key.1.1 3) false ↔
      (key.1.1 3).val = (determinantSquarefreePart (p.map f)).natDegree := by
  let sf := sturmPreprocessSquarefree p key
  have he := sturmHighestAccept_spec f sf hSF.1 (hSF.2.symm ▸ hCap)
    (present 3) (key.1.1 3) false (fun j => h 3 j)
  have hs : sf.specialize f = determinantSquarefreePart (p.map f) := hSF.2
  rw [hs] at he
  simpa only [decide_eq_false (determinantSquarefreePart_nonzero _ hp), and_true] using he

/-- With correct squarefree and test data, the common-factor check accepts precisely the degree of
their specialized gcd. -/
theorem sturmPreprocessCommon_spec (h : SturmPreprocessColumnData f p g key present)
    (hp : p.map f ≠ 0)
    (hSF : let sf := sturmPreprocessSquarefree p key
      f sf.denominator ≠ 0 ∧ sf.specialize f = determinantSquarefreePart (p.map f))
    (hS : (key.1.1 3).val = (determinantSquarefreePart (p.map f)).natDegree)
    (hG : (key.1.1 4).val = (g.map f).natDegree) (hZ : key.2.2 = decide (g.map f = 0)) :
    SturmFirstAccept (present 5) (key.1.1 3) (key.1.1 5) ↔
      (key.1.1 5).val = (EuclideanDomain.gcd (determinantSquarefreePart (p.map f)) (g.map
        f)).natDegree := by
  let sf := sturmPreprocessSquarefree p key
  let b := SymbolicSturmRow.ofPolynomial g
  have hs : sf.specialize f = determinantSquarefreePart (p.map f) := hSF.2
  have hn : sf.specialize f ≠ 0 := by
    rw [hs]
    exact determinantSquarefreePart_nonzero _ hp
  have he := sturmFirstAccept_spec f sf b hSF.1 (by simp [b, SymbolicSturmRow.ofPolynomial]) hn
    (present 5) (key.1.1 3) (key.1.1 4) (key.1.1 5) key.2.2
    (hS.trans (congrArg Polynomial.natDegree hs).symm)
    (by simpa only [b, SymbolicSturmRow.specialize_ofPolynomial] using hG)
    (by simpa only [b, SymbolicSturmRow.specialize_ofPolynomial] using hZ)
    (fun j => h 5 j)
  simpa only [hs, b, SymbolicSturmRow.specialize_ofPolynomial] using he

/-- Use the candidate key to form the first symbolic row of the Tarski sequence. -/
noncomputable def sturmPreprocessFirst (p g : Polynomial R) {e : ℕ} (key : SturmPreprocessKey e) :
    SymbolicSturmRow R :=
  (SymbolicSturmRow.ofPolynomial p).tarskiFirst (SymbolicSturmRow.ofPolynomial g) key.1.tags

/-- Correct squarefree and common-factor data make the first row specialize to the nonvanishing-test
part with nonzero denominator. -/
theorem specialize_sturmPreprocessFirst (hp : p.map f ≠ 0)
    (hSF : let sf := sturmPreprocessSquarefree p key
      f sf.denominator ≠ 0 ∧ sf.specialize f = determinantSquarefreePart (p.map f))
    (hS : (key.1.1 3).val = (determinantSquarefreePart (p.map f)).natDegree)
    (hG : (key.1.1 4).val = (g.map f).natDegree)
    (hC : (key.1.1 5).val = (EuclideanDomain.gcd (determinantSquarefreePart (p.map f)) (g.map
      f)).natDegree) :
    let first := sturmPreprocessFirst p g key
    f first.denominator ≠ 0 ∧
      first.specialize f = determinantNonzeroTestPart (determinantSquarefreePart (p.map f))
        (g.map f) := by
  let sf := sturmPreprocessSquarefree p key
  let b := SymbolicSturmRow.ofPolynomial g
  have hs : sf.specialize f = determinantSquarefreePart (p.map f) := hSF.2
  have hn : sf.specialize f ≠ 0 := by
    rw [hs]
    exact determinantSquarefreePart_nonzero _ hp
  have he := SymbolicSturmRow.specialize_nonzeroTest f sf b hSF.1
    (by simp [b, SymbolicSturmRow.ofPolynomial]) hn
  dsimp only at he
  simp only [hs, b, SymbolicSturmRow.specialize_ofPolynomial] at he
  change f (sf.removeCommon b (key.1.1 3).val (key.1.1 4).val (key.1.1 5).val).denominator ≠ 0 ∧
    (sf.removeCommon b (key.1.1 3).val (key.1.1 4).val (key.1.1 5).val).specialize f = _
  rw [hS, hG, hC]
  exact he

/-- With a correct first-row specialization, the check for its degree accepts exactly the true
degree. -/
theorem sturmPreprocessFirst_spec (h : SturmPreprocessColumnData f p g key present)
    (hp : p.map f ≠ 0)
    (hCap : (determinantNonzeroTestPart (determinantSquarefreePart (p.map f)) (g.map
      f)).natDegree < 2 ^ e)
    (hFirst : let a := sturmPreprocessFirst p g key
      f a.denominator ≠ 0 ∧
      a.specialize f = determinantNonzeroTestPart (determinantSquarefreePart (p.map f)) (g.map f)) :
    SturmHighestAccept (present 6) (key.1.1 6) false ↔
      (key.1.1 6).val = (determinantNonzeroTestPart (determinantSquarefreePart (p.map f))
        (g.map f)).natDegree := by
  let a := sturmPreprocessFirst p g key
  have hf : a.specialize f = determinantNonzeroTestPart (determinantSquarefreePart (p.map f))
    (g.map f) := hFirst.2
  have he := sturmHighestAccept_spec f a hFirst.1 (hf.symm ▸ hCap)
    (present 6) (key.1.1 6) false (fun j => h 6 j)
  have hn := determinantNonzeroTestPart_nonzero (determinantSquarefreePart (p.map f)) (g.map f)
    (determinantSquarefreePart_nonzero _ hp)
  rw [hf] at he
  simpa only [decide_eq_false hn, and_true] using he

/-- The final degree and zero check describes the specialized first-row derivative multiplied by the
test. -/
theorem sturmPreprocessDividend_spec (h : SturmPreprocessColumnData f p g key present)
    (hCap : ((determinantNonzeroTestPart (determinantSquarefreePart (p.map f)) (g.map
      f)).derivative *
      g.map f).natDegree < 2 ^ e)
    (hFirst : let a := sturmPreprocessFirst p g key
      f a.denominator ≠ 0 ∧
      a.specialize f = determinantNonzeroTestPart (determinantSquarefreePart (p.map f)) (g.map f)) :
    let d := (determinantNonzeroTestPart (determinantSquarefreePart (p.map f)) (g.map
      f)).derivative * g.map f
    SturmHighestAccept (present 7) (key.1.1 7) key.1.2 ↔
      (key.1.1 7).val = d.natDegree ∧ key.1.2 = decide (d = 0) := by
  intro d
  let a := sturmPreprocessFirst p g key
  let b := SymbolicSturmRow.ofPolynomial g
  let prod := a.derivative.mul b
  have hf : a.specialize f = determinantNonzeroTestPart (determinantSquarefreePart (p.map f))
    (g.map f) := hFirst.2
  have hd : f prod.denominator ≠ 0 := by
    change f (a.denominator * 1) ≠ 0
    rw [mul_one]
    exact hFirst.1
  have he : prod.specialize f = d := by
    simp only [prod, SymbolicSturmRow.specialize_mul, SymbolicSturmRow.specialize_derivative,
      b, SymbolicSturmRow.specialize_ofPolynomial, hf, d]
  have hw := sturmHighestAccept_spec f prod hd (he.symm ▸ hCap)
    (present 7) (key.1.1 7) key.1.2 (fun j => h 7 j)
  rw [he] at hw
  exact hw

end RelativizedClasses
