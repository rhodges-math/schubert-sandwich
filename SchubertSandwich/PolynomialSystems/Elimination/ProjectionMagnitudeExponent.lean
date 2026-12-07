import SchubertSandwich.PolynomialSystems.Elimination.GramProjectionMagnitude
import SchubertSandwich.PolynomialSystems.Elimination.SamplingMagnitudeExponent

/-! # The coefficient-width multiplier of one projection step -/

namespace PolynomialSystems

/-- This factor bounds the contribution of the moment direction to the binary height. -/
abbrev samplingDirectionHeightFactor (n d t L : ℕ) : ℕ :=
  (t + samplingDimensionExponent t L * 2 + 1) * n * sampleFactorBound n d

/-- This factor bounds the binary height of chart coordinates. -/
abbrev samplingCoordinateHeightFactor (n d t L : ℕ) : ℕ :=
  let H := samplingDimensionExponent t L
  let R := samplingResultantHeightFactor n d t L + samplingDirectionHeightFactor n d t L
  H + 1 + (sampleFactorBound n d + R) + 1

/-- This factor includes the binary-height growth from substituting the chart. -/
abbrev samplingTestHeightFactor (n d t L : ℕ) : ℕ :=
  let R := samplingResultantHeightFactor n d t L + samplingDirectionHeightFactor n d t L
  let U := samplingCoordinateHeightFactor n d t L
  sampleFactorBound n d + R + (U + (1 + U * d) + 1) + 1

/-- This factor includes the binary-height growth of the Gram determinants. -/
abbrev samplingProjectionHeightFactor (n d t L : ℕ) : ℕ :=
  let C := sampleFactorBound n d + sampleTestDegreeBound n d
  let I := samplingDimensionExponent t L + L + 1
  let T := samplingTestHeightFactor n d t L
  T + (I * C + ((I + T * 2) + 1) * C) + 1

/-- The projected weight fits a scaled binary power using the input coefficient width. -/
theorem samplingProjection_scaledExponent {m n d t L W : ℕ} (hn : n + 2 ≤ t)
    (hm : WithinExponent L m) (hd : WithinExponent L d) :
    ScaledExponent W (samplingProjectionHeightFactor n d t L)
      (samplingProjectionWeight n d (samplingResultantWeight m n d (2 ^ W)) (2 ^ W)) := by
  let H := samplingDimensionExponent t L
  let F := sampleFactorBound n d
  let C := F + sampleTestDegreeBound n d
  let B := 2 ^ W
  let A := samplingResultantWeight m n d B
  have hR := samplingResultant_scaledExponent (W := W) hn hm hd
  have hF : WithinExponent H F := (projectionDimension_exponent hn hd).1
  have hN : WithinExponent t n := (WithinExponent.self t).narrow (by omega)
  have hDirection : WithinExponent (samplingDirectionHeightFactor n d t L)
    (samplingDirectionWeight n d) :=
    (((hN.mul (hF.pow 2)).succ).pow n).pow F
  have hWeight := hR.mul (ScaledExponent.ofWithin hDirection)
  have hPower : ScaledExponent W F (2 ^ F) := ScaledExponent.ofWithin le_rfl
  have hCoord : ScaledExponent W (samplingCoordinateHeightFactor n d t L)
    (samplingCoordinateWeight n d A) := by
    have h := ((ScaledExponent.ofWithin hF.succ).mul (hPower.mul hWeight)).succ
    change ScaledExponent W (samplingCoordinateHeightFactor n d t L)
      (1 + ((F + 1) * (2 ^ F * (A * samplingDirectionWeight n d))))
    rw [Nat.add_comm 1]
    exact h
  have hInput : ScaledExponent W 1 B := Nat.pow_le_pow_right (by decide) (by omega)
  have hTest : ScaledExponent W (samplingTestHeightFactor n d t L) (samplingTestWeight n d A B) :=
    (hPower.mul hWeight).add (hCoord.add (hInput.mul (hCoord.pow d)))
  have hT : WithinExponent (H + L) (sampleTestDegreeBound n d) := hF.mul (max_le
    (WithinExponent.one L) hd)
  let I := H + L + 1
  have hC : WithinExponent I C := (hF.add hT).mono (by omega)
  have h := hTest.add ((ScaledExponent.ofWithin (hC.factorial)).mul
    ((((ScaledExponent.ofWithin hC).mul (hTest.pow 2)).succ).pow C))
  change ScaledExponent W (samplingProjectionHeightFactor n d t L)
    (samplingTestWeight n d A B + C.factorial * (1 + C * samplingTestWeight n d A B ^ 2) ^ C)
  rw [Nat.add_comm 1]
  exact h

end PolynomialSystems
