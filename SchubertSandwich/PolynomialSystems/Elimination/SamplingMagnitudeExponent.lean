import SchubertSandwich.PolynomialSystems.Elimination.SamplingResultantMagnitude
import SchubertSandwich.PolynomialSystems.Elimination.ProjectionResourceBounds
import SchubertSandwich.PolynomialSystems.Elimination.ScaledExponent

/-! # Resultant coefficient widths as a function of the input width -/

namespace PolynomialSystems

/-- This exponent controls the dimension-dependent factors in the sampling bounds. -/
abbrev samplingDimensionExponent (t L : ℕ) : ℕ := (2 * t + L + 4) * (t + 1)

/-- This factor bounds coefficient growth in the feasibility deformation. -/
abbrev samplingLineHeightFactor (n t L : ℕ) : ℕ := 3 + (t + (L + 4) * (n + 1) + 1) + 1

/-- This factor includes the product of the gradient rows in the stationarity polynomial. -/
abbrev stationarityHeightFactor (n t L : ℕ) : ℕ :=
  let R := samplingLineHeightFactor n t L
  (t * (n + 2) + (t + (L + R) * 2) * (n + 2)) + (t + R * 2) + 1

/-- This factor bounds the deformation resultant's binary height. -/
abbrev samplingResultantHeightFactor (n d t L : ℕ) : ℕ :=
  let N := resultantMatrixBound (n + 1) (sampleEquationDegree n d)
  let H := samplingDimensionExponent t L
  let S := stationarityHeightFactor n t L
  H * N + (t + ((1 + L + t) + (1 + S + t + 1))) * N

/-- The selected coefficients of the resultant satisfy a scaled binary height bound. -/
theorem samplingResultant_scaledExponent {m n d t L W : ℕ} (hn : n + 2 ≤ t)
    (hm : WithinExponent L m) (hd : WithinExponent L d) :
    ScaledExponent W (samplingResultantHeightFactor n d t L) (samplingResultantWeight m n d (2 ^
      W)) := by
  let H := samplingDimensionExponent t L
  let N := resultantMatrixBound (n + 1) (sampleEquationDegree n d)
  let B := 2 ^ W
  let hTwo : ScaledExponent W 1 2 := ScaledExponent.ofWithin le_rfl
  let hInput : ScaledExponent W 1 B := Nat.pow_le_pow_right (by decide) (by omega)
  have hN : WithinExponent H N := (projectionDimension_exponent hn hd).2
  have hn₁ : WithinExponent t (n + 1) := (WithinExponent.self t).narrow (by omega)
  have hn₂ : WithinExponent t (n + 2) := (WithinExponent.self t).narrow hn
  have hRows : WithinExponent (L + 4) (6 * m + 3) := by
    have h := ((show WithinExponent 3 6 by decide).mul hm).add (show WithinExponent 2 3 by decide)
    exact h.mono (by omega)
  have hMoment := (hn₁.mul (hRows.pow (n + 1))).succ
  have hmagnitude : WithinExponent (t + (L + 4) * (n + 1) + 1)
      (1 + (n + 1) * (6 * m + 3) ^ (n + 1)) := by
    simpa only [Nat.add_comm 1] using hMoment
  have hLine : ScaledExponent W (samplingLineHeightFactor n t L) (samplingLineWeight m n B) :=
    (hTwo.mul hInput.succ).add (ScaledExponent.ofWithin hmagnitude)
  have hDegree : ScaledExponent W L d := ScaledExponent.ofWithin hd
  have hDim : ScaledExponent W t (n + 1) := ScaledExponent.ofWithin hn₁
  have hStation : ScaledExponent W (stationarityHeightFactor n t L)
      (stationarityWeightBound (n + 1) (n + 1) d (samplingLineWeight m n B)) :=
    ((ScaledExponent.ofWithin (hn₂.factorial)).mul ((hDim.mul ((hDegree.mul hLine).pow 2)).pow (n
      + 2))).add
      (hDim.mul (hLine.pow 2))
  have hOuter : ScaledExponent W (1 + L + t) (2 * d * (n + 2)) :=
    (hTwo.mul hDegree).mul (ScaledExponent.ofWithin hn₂)
  have hWeight := (ScaledExponent.ofWithin (hN.factorial)).mul
    (((ScaledExponent.ofWithin hn₂).max (hOuter.mul ((hTwo.mul hStation).add hDim))).pow N)
  exact hWeight

end PolynomialSystems
