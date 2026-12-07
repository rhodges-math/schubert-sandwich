import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Preprocess.Accept

/-! # The input degree scans and the square-free preprocessing step -/

namespace RelativizedClasses

open PolynomialSystems Polynomial

variable {R : Type*} [CommRing R] (f : R →+* ℝ) (p g : Polynomial R)
variable {e : ℕ} (key : SturmPreprocessKey e) (present : Fin 8 → Fin (2 ^ e) → Bool)

/-- The root-polynomial check passes exactly at its true degree and for a nonzero polynomial. -/
theorem sturmPreprocessRoot_spec (hCap : (p.map f).natDegree < 2 ^ e)
    (h : SturmPreprocessColumnData f p g key present) :
    SturmHighestAccept (present 0) (key.1.1 0) false ↔
      (key.1.1 0).val = (p.map f).natDegree ∧ p.map f ≠ 0 := by
  let a := SymbolicSturmRow.ofPolynomial p
  have he := sturmHighestAccept_spec f a (by simp [a, SymbolicSturmRow.ofPolynomial])
    (by simpa only [a, SymbolicSturmRow.specialize_ofPolynomial] using hCap)
    (present 0) (key.1.1 0) false (fun j => h 0 j)
  simp only [a, SymbolicSturmRow.specialize_ofPolynomial] at he
  by_cases hz : p.map f = 0 <;> simpa [hz] using he

/-- The derivative check passes exactly at the true specialized derivative degree and zero flag. -/
theorem sturmPreprocessDerivative_spec (hCap : (p.map f).derivative.natDegree < 2 ^ e)
    (h : SturmPreprocessColumnData f p g key present) :
    SturmHighestAccept (present 1) (key.1.1 1) key.2.1 ↔
      (key.1.1 1).val = (p.map f).derivative.natDegree ∧ key.2.1 = decide ((p.map f).derivative
        = 0) := by
  let a := (SymbolicSturmRow.ofPolynomial p).derivative
  have he := sturmHighestAccept_spec f a (by
    simp [a, SymbolicSturmRow.derivative, SymbolicSturmRow.ofPolynomial])
    (by simpa only [a, SymbolicSturmRow.specialize_derivative,
      SymbolicSturmRow.specialize_ofPolynomial] using hCap)
    (present 1) (key.1.1 1) key.2.1 (fun j => h 1 j)
  simpa only [a, SymbolicSturmRow.specialize_derivative, SymbolicSturmRow.specialize_ofPolynomial]
    using he

/-- The test-polynomial check accepts exactly its true specialized degree and zero flag. -/
theorem sturmPreprocessTest_spec (hCap : (g.map f).natDegree < 2 ^ e)
    (h : SturmPreprocessColumnData f p g key present) :
    SturmHighestAccept (present 4) (key.1.1 4) key.2.2 ↔
      (key.1.1 4).val = (g.map f).natDegree ∧ key.2.2 = decide (g.map f = 0) := by
  let b := SymbolicSturmRow.ofPolynomial g
  have he := sturmHighestAccept_spec f b (by simp [b, SymbolicSturmRow.ofPolynomial])
    (by simpa only [b, SymbolicSturmRow.specialize_ofPolynomial] using hCap)
    (present 4) (key.1.1 4) key.2.2 (fun j => h 4 j)
  simpa only [b, SymbolicSturmRow.specialize_ofPolynomial] using he

/-- With the derivative tag correct, the repeated-factor check accepts precisely the gcd degree of
the specialized root polynomial and its derivative. -/
theorem sturmPreprocessRepeated_spec (h : SturmPreprocessColumnData f p g key present)
    (hp : p.map f ≠ 0) (hP : (key.1.1 0).val = (p.map f).natDegree)
    (hD : (key.1.1 1).val = (p.map f).derivative.natDegree)
    (hZ : key.2.1 = decide ((p.map f).derivative = 0)) :
    SturmFirstAccept (present 2) (key.1.1 0) (key.1.1 2) ↔
      (key.1.1 2).val = (EuclideanDomain.gcd (p.map f) (p.map f).derivative).natDegree := by
  let a := SymbolicSturmRow.ofPolynomial p
  have ha : f a.denominator ≠ 0 := by simp [a, SymbolicSturmRow.ofPolynomial]
  have he := sturmFirstAccept_spec f a a.derivative ha
    (show f a.derivative.denominator ≠ 0 from ha)
    (by simpa only [a, SymbolicSturmRow.specialize_ofPolynomial] using hp)
    (present 2) (key.1.1 0) (key.1.1 1) (key.1.1 2) key.2.1
    (by simpa only [a, SymbolicSturmRow.specialize_ofPolynomial] using hP)
    (by simpa only [a, SymbolicSturmRow.specialize_derivative,
      SymbolicSturmRow.specialize_ofPolynomial] using hD)
    (by simpa only [a, SymbolicSturmRow.specialize_derivative,
      SymbolicSturmRow.specialize_ofPolynomial] using hZ)
    (fun j => h 2 j)
  simpa only [a, SymbolicSturmRow.specialize_derivative, SymbolicSturmRow.specialize_ofPolynomial]
    using he

/-- Construct the symbolic squarefree row from the root, derivative and repeated-factor degrees in
the key. -/
noncomputable def sturmPreprocessSquarefree (p : Polynomial R) {e : ℕ} (key : SturmPreprocessKey
    e) :
    SymbolicSturmRow R :=
  (SymbolicSturmRow.ofPolynomial p).squarefree (key.1.1 0).val (key.1.1 1).val (key.1.1 2).val

/-- Correct preprocessing degrees make the symbolic squarefree row specialize to the determinant
squarefree part with nonzero denominator. -/
theorem specialize_sturmPreprocessSquarefree (hp : p.map f ≠ 0)
    (hP : (key.1.1 0).val = (p.map f).natDegree) (hD : (key.1.1 1).val = (p.map
      f).derivative.natDegree)
    (hG : (key.1.1 2).val = (EuclideanDomain.gcd (p.map f) (p.map f).derivative).natDegree) :
    let sf := sturmPreprocessSquarefree p key
    f sf.denominator ≠ 0 ∧ sf.specialize f = determinantSquarefreePart (p.map f) := by
  let a := SymbolicSturmRow.ofPolynomial p
  let hp' : a.specialize f ≠ 0 := by
    simpa only [a, SymbolicSturmRow.specialize_ofPolynomial] using hp
  have he := SymbolicSturmRow.specialize_squarefree f a (by simp [a, SymbolicSturmRow.ofPolynomial])
    hp'
  dsimp only at he
  rw [SymbolicSturmRow.specialize_ofPolynomial] at he
  unfold sturmPreprocessSquarefree
  rw [hP, hD, hG]
  exact he

private theorem normalizedGCDQuotient_nonzero (p g : Polynomial ℝ) (hp : p ≠ 0) :
    p / normalize (EuclideanDomain.gcd p g) ≠ 0 := by
  let h := EuclideanDomain.gcd p g
  have hd : h ∣ p := EuclideanDomain.gcd_dvd_left p g
  have hn : h ≠ 0 := fun hz => hp (zero_dvd_iff.mp (hz ▸ hd))
  have hh := EuclideanDomain.mul_div_cancel' (monic_normalize hn).ne_zero ((normalize_associated
    h).dvd.trans hd)
  intro hz
  change p / normalize h = 0 at hz
  rw [hz, mul_zero] at hh
  exact hp hh.symm

/-- The determinant squarefree part of a nonzero real polynomial is nonzero. -/
theorem determinantSquarefreePart_nonzero (p : Polynomial ℝ) (hp : p ≠ 0) :
    determinantSquarefreePart p ≠ 0 := by
  rw [determinantSquarefreePart_eq hp, neffSquarefreePart]
  exact normalizedGCDQuotient_nonzero p p.derivative hp

/-- Removing roots where the test vanishes from a nonzero polynomial leaves a nonzero polynomial. -/
theorem determinantNonzeroTestPart_nonzero (p g : Polynomial ℝ) (hp : p ≠ 0) :
    determinantNonzeroTestPart p g ≠ 0 := by
  let h := EuclideanDomain.gcd p g
  have hd : h ∣ p := EuclideanDomain.gcd_dvd_left p g
  have hn : h ≠ 0 := fun hz => hp (zero_dvd_iff.mp (hz ▸ hd))
  have he : normalize h ∣ p := (normalize_associated h).dvd.trans hd
  rw [determinantNonzeroTestPart, determinantPolynomialGcdInitial_eq,
    determinantPolynomialQuotient_eq hp (monic_normalize hn).ne_zero (natDegree_le_of_dvd he hp)]
  exact normalizedGCDQuotient_nonzero p g hp

end RelativizedClasses
