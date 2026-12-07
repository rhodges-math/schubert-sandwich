import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.CapacityInterpolation
import SchubertSandwich.PolynomialSystems.Elimination.SplitBaseDegree

/-! # Signed integer room for the projection columns of the final chart -/

namespace PolynomialSystems

open RelativizedClasses MvPolynomial

private theorem samplingProjectionTest_signedFits {m n d b t L W V q a : ℕ}
    (g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ)) (s : SamplingShape m n d)
    (addr : SamplingProjectionAddress m n d) (hd : 1 < d) (hn : n + 2 ≤ t)
    (hm : WithinExponent L m) (hD : WithinExponent L d)
    (hGd : ∀ i, (g i).totalDegree ≤ d - 1)
    (hGm : ∀ i, ((intMagnitudeMeasure.mvCoefficients (Fin b)).mvCoefficients (Fin n)).weight
      (g i) ≤ 2 ^ W)
    (hW : WithinExponent V (W + 1))
    (hAddress : V + 512 * (samplingDimensionExponent t L + 1) ≤ a) (hq : 6 * a + 9 ≤ q)
    (e : Fin b →₀ ℕ) :
    signedWordFits (2 ^ q) ((samplingProjectionTest g s addr).coeff e) := by
  let H := samplingDimensionExponent t L
  let A := samplingResultantWeight m n d (2 ^ W)
  let M := intMagnitudeMeasure.mvCoefficients (Fin b)
  have hA := sampleResultantCoefficient_weight_le M g s (2 ^ W) hd
    (Nat.one_le_of_lt (Nat.two_pow_pos _)) hGd hGm
  have hProj : ScaledExponent W (2 ^ (64 * H)) (samplingProjectionWeight n d A (2 ^ W)) :=
    (samplingProjection_scaledExponent (W := W) hn hm hD).mono (samplingProjectionHeightFactor_le
      hn hD)
  have hCol : WithinExponent ((W + 1) * 2 ^ (64 * H)) (M.weight (samplingProjectionTest g s
    addr)) :=
    hProj.narrow (samplingProjectionTest_weight_le M g s A (2 ^ W) hA hGm addr)
  have hMargin : 64 * H ≤ 512 * (H + 1) :=
    (Nat.mul_le_mul_right H (by decide : 64 ≤ 512)).trans
      (Nat.mul_le_mul_left 512 (Nat.le_succ H))
  have hRoom : WithinExponent a ((W + 1) * 2 ^ (64 * H)) :=
    (hW.mul (show WithinExponent (64 * H) (2 ^ (64 * H)) from le_rfl)).mono
      ((Nat.add_le_add_left hMargin V).trans hAddress)
  apply signedWordFits_of_abs_le (sturmArithmeticAddress_lt hRoom hq)
  rw [← Int.natCast_natAbs]
  exact_mod_cast (intMagnitudeMeasure.mvWeight_coeff_le (samplingProjectionTest g s addr)
    e).trans hCol

/-- Both parts of the last augmented projection have exact signed coefficients
at the shared word precision. -/
theorem freeChartProjection_signedFits {m w D d t L W V base q a : ℕ}
    (e : Fin w ≃ Fin 1 ⊕ Fin 0) (g : Fin m → MvPolynomial (Fin w) ℤ)
    (hd : 1 < d) (hn : 3 ≤ t) (hm : WithinExponent L m) (hD : WithinExponent L d)
    (hCap : D ≤ d - 1) (hDegree : ∀ i, (g i).totalDegree ≤ D)
    (hWeight : ∀ i, WithinExponent W ((intMagnitudeMeasure.mvCoefficients (Fin w)).weight (g i)))
    (hW : WithinExponent V (W + 1))
    (hAddress : V + 512 * (samplingDimensionExponent t L + 1) ≤ a)
    (capacity : FreeChartCapacity m D d t L W base q a) :
    (∀ i, signedWordFits (2 ^ q) ((projectedBlockFamily e g d i).coeff 0)) ∧
      (∀ i, signedWordFits (2 ^ q) ((projectedSturmFamily e g d i).coeff 0)) := by
  let G := fun j => splitBlockPolynomial e (g j)
  let M := intMagnitudeMeasure.mvCoefficients (Fin 0)
  let Deg := mvTotalDegreeMeasure (Fin 0) ℤ
  have hGd (i : Fin m) : (G i).totalDegree ≤ d - 1 :=
    (splitBlockPolynomial_totalDegree_le e (g i)).trans ((hDegree i).trans hCap)
  have hGd' (i : Fin m) : Deg.mvCoeffDegree (G i) ≤ D :=
    (splitBlockPolynomial_baseDegree_le e (g i)).trans (hDegree i)
  have hGm (i : Fin m) : (M.mvCoefficients (Fin 1)).weight (G i) ≤ 2 ^ W :=
    (intMagnitudeMeasure.splitBlockPolynomial_weight_le e (g i)).trans (hWeight i)
  have hN : 1 + 2 ≤ t := hn
  constructor
  · intro i
    let a := (samplingProjectionOrdinal m 1 d).index.symm i
    change signedWordFits (2 ^ q) ((samplingProjectionTest G a.1 a.2).coeff 0)
    exact samplingProjectionTest_signedFits G a.1 a.2 hd hN hm hD hGd hGm hW hAddress
      capacity.sturm.exponent 0
  · intro i
    let a := (sparseProjectionOrdinal m 1 d).index.symm i
    obtain ⟨hp, hr, _, _, hpW, hrW⟩ :=
      samplingSturmInputs_bounds Deg M G a.1 a.2.1 hd hN hm hD hGd hGd' hGm
    change signedWordFits (2 ^ q)
      ((sturmProjectionColumn (sampleParameterPolynomial G a.1)
        (samplingRootSparsePolynomial G a.1 a.2.1) a.2.2).coeff 0)
    exact capacity.sturm.column_signedWordFits _ _ hpW hrW hp hr a.2.2 0

/-- The final derivative tests fit at the shared signed precision. -/
theorem renegarFreeChartProjection_signedFits (limit stage : ℕ) (shape : RealQEShape)
    (within : stage ≤ limit) (S : BlockState [])
    (description : (renegarAugmentedParameters (limit + 1) shape stage).Describes S)
    (e : Fin 1 ≃ Fin 1 ⊕ Fin 0) :
    let p := renegarAugmentedParameters (limit + 1) shape stage
    let q := renegarSturmWordExponent (limit + 1) shape
    let g := S.freeChartIntegerTests p.degree
    (∀ i, signedWordFits (2 ^ q) ((projectedBlockFamily e g p.evenDegree i).coeff 0)) ∧
      (∀ i, signedWordFits (2 ^ q) ((projectedSturmFamily e g p.evenDegree i).coeff 0)) := by
  intro p q g
  obtain ⟨ht, hm, hd, _, _, hW, _, _, hAddr, _⟩ :=
    renegarFreeChart_shape_budget limit stage shape within
  change WithinExponent (freeChartShapeSize (renegarBlockScale shape) stage) (p.tests *
    (p.degree + 1)) at hm
  rw [description.tests_eq] at hm
  exact freeChartProjection_signedFits e g p.evenDegree_gt_one ht hm hd
    p.degree_le_evenDegree_sub_one
    (S.freeChartIntegerTests_degree_le description.degree_le)
    (S.freeChartIntegerTests_weight_le description.degree_le description.weight)
    hW hAddr (renegarFreeChart_capacity_describes limit stage shape within S description)

end PolynomialSystems
