import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Bank.Capture
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.DeformBank.Resources

/-! # Resource bounds for the objective and deformation rows with saved atoms -/

namespace RelativizedClasses

/-- Two parallel subtractions and five routes produce the objective and deformation rows. -/
theorem samplingObjectiveTail_resource (sourceWidth q m n d radix address : ℕ) :
    let T := samplingObjectiveTail sourceWidth q m n d radix address
    T.depth = 4 * q + 25 ∧ T.width ≤ max sourceWidth ((n + 2) * 2 ^ (3 * q + 5)) := by
  intro T
  let S := bitSource sourceWidth
  let L := samplingLiftBank S q m n d radix address
  let active i := decide (PolynomialSystems.samplingProjectionRowFresh m n d address i)
  let values i := PolynomialSystems.readSamplingProjectionRow m n d address i + 1
  let moment := stationarityMomentRoute (n + 1) radix d values
  let D := stationarityDeformationBank L q (n + 1) radix active moment
  let bound := (n + 2) * 2 ^ (3 * q + 5)
  obtain ⟨hLdepth, hLwidth⟩ := samplingLiftBank_resource S q m n d radix address
  obtain ⟨hDdepth, hDwidth⟩ := stationarityDeformationBank_resource L q (n + 1) radix active moment
  have hB : (n + 1) * 2 ^ (3 * q + 5) ≤ bound := Nat.mul_le_mul_right _ (by omega)
  have hSmall : (n + 1) * 2 ^ (3 * q + 4) ≤ bound :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))).trans hB
  have hRows : (n + 2) * (2 ^ q * 2 ^ q) ≤ bound := by
    rw [← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  constructor
  · change D.depth + 1 = _
    change L.depth = 0 + (2 * q + 12) at hLdepth
    change D.depth = L.depth + (2 * q + 12) at hDdepth
    omega
  · change max D.width ((n + 2) * (2 ^ q * 2 ^ q)) ≤ max sourceWidth bound
    apply max_le _ (hRows.trans (le_max_right _ _))
    refine hDwidth.trans (max_le ?_ (hB.trans (le_max_right _ _)))
    exact hLwidth.trans (max_le (le_max_left _ _) (hSmall.trans (le_max_right _ _)))

/-- Capturing the original registers adds one route and the length of the saved suffix. -/
theorem samplingObjectiveCapture_resource (source : LayerSchedule)
    (q m n d radix address extra : ℕ) (save : ℕ → AddressedGate) :
    let T := samplingObjectiveTail source.width q m n d radix address
    let S := samplingObjectiveCapture source q m n d radix address extra save
    S.literalCount = source.literalCount ∧ S.resultCount = T.width + extra ∧
      S.depth = source.depth + (4 * q + 26) ∧
      S.width ≤ max source.width ((n + 2) * 2 ^ (3 * q + 5)) + extra := by
  intro T S
  obtain ⟨hDepth, hWidth⟩ := samplingObjectiveTail_resource source.width q m n d radix address
  refine ⟨rfl, rfl, ?_, ?_⟩
  · change source.depth + (1 + T.depth) = _
    change T.depth = _ at hDepth
    omega
  · change max source.width (T.width + extra) ≤ _
    apply max_le ((le_max_left _ _).trans (Nat.le_add_right _ _))
    exact Nat.add_le_add_right hWidth extra

end RelativizedClasses
