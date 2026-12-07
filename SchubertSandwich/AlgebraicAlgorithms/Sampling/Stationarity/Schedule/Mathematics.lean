import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Gradient.BankCorrect
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Gradient.BankCorrection

/-! # The stationarity polynomial of flattened rows -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial Matrix

/-- The spatial gradient of every row includes the objective in slot zero. -/
noncomputable def stationarityRowsGradient {slots vars cols : ℕ} (first : ℕ)
    (hSpatial : first + cols ≤ vars) (p : Fin (slots + 1) → MvPolynomial (Fin vars) ℤ) :
    Matrix (Fin (slots + 1)) (Fin cols) (MvPolynomial (Fin vars) ℤ) :=
  fun row col => pderiv (stationaritySpatialCoordinate first hSpatial col) (p row)

/-- The Gram matrix uses identity entries for the inactive diagonal slots. -/
noncomputable def stationarityRowsGram {slots vars cols : ℕ} (first : ℕ)
    (hSpatial : first + cols ≤ vars) (active : ℕ → Bool)
    (p : Fin (slots + 1) → MvPolynomial (Fin vars) ℤ) :
    Matrix (Fin (slots + 1)) (Fin (slots + 1)) (MvPolynomial (Fin vars) ℤ) :=
  fun i j => gradientGramEntry active (stationarityRowsGradient first hSpatial p) i j

/-- The square sum skips slot zero. Zero constraint rows contribute zero. -/
noncomputable def stationarityRowsSquares {slots vars : ℕ}
    (p : Fin (slots + 1) → MvPolynomial (Fin vars) ℤ) : MvPolynomial (Fin vars) ℤ :=
  ∑ i : Fin slots, (p i.succ) ^ 2

/-- The determinant and squared constraints are formed from the same row source. -/
noncomputable def stationarityRowsPolynomial {slots vars cols : ℕ} (first : ℕ)
    (hSpatial : first + cols ≤ vars) (active : ℕ → Bool)
    (p : Fin (slots + 1) → MvPolynomial (Fin vars) ℤ) : MvPolynomial (Fin vars) ℤ :=
  (stationarityRowsGram first hSpatial active p).det + stationarityRowsSquares p

end RelativizedClasses
