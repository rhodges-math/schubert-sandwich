import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.MomentBank
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Augmented.BlockState

/-! # Exact parameter, Thom tests and sparse query products in one frame -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

/-- A retained chart packet supplies one dense prefix for each coordinate, atom and parameter. -/
structure ChartMomentPacketReads {m n b d : ℕ} (q base : ℕ) (read : ℕ → Bool)
    (g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ)) (s : SamplingShape m n d)
      : Prop where
  coordinates (j : Option (Fin n)) (bit : Fin (2 ^ q * 2 ^ q)) :
    read ((liftCoordinateEquiv n j).val * (2 ^ q * 2 ^ q) + bit.val) =
      polynomialPrefixBits (samplingChartWordHom q b base (sampleChartCoordinates g s j)) bit
  atoms : SamplingLiftCoefficientReader q (fun i => read ((n + 1) * (2 ^ q * 2 ^ q) + i))
    (fun j => radixPolynomial base (flattenFiber n b (g j)))
  parameter (bit : Fin (2 ^ q * 2 ^ q)) :
    read ((n + 1) * (2 ^ q * 2 ^ q) + m * (2 ^ q * 2 ^ q) + bit.val) =
      polynomialPrefixBits (samplingChartWordHom q b base (sampleParameterPolynomial g s)) bit

/-- Every port in the output admits exact polynomial interpretation over the base variables. -/
theorem chartMomentBank_read {source : LayerSchedule} {q t b m n d base : ℕ}
    (hb : 1 < base) (hd : d < base) (hSpace : base ^ n ≤ 2 ^ q)
    (hFactors : (n + 1) * (d + 1) + 1 ≤ 2 ^ q) (hRows : m ≤ 2 ^ q)
    (hCount : base ^ (b + 1) ≤ 2 ^ q) (hWhole : base ^ (n + b) ≤ 2 ^ q)
    (hOrder : 1 < 2 ^ q) (hOrders : sampleFactorBound n d + 1 ≤ 2 ^ q)
    (hSparse : sparseSturmSupport (sampleFactorBound n d) * 2 ≤ 2 ^ t)
    (input : Fin source.literalCount → Bool)
    (g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ)) (s : SamplingShape m n d)
    (hDegree : ∀ (row : Fin m) (e : Fin n →₀ ℕ), ((g row).coeff e).totalDegree < base)
    (hFlat : ∀ row, (flattenFiber n b (g row)).totalDegree < base)
    (hParameter : (flattenUnivariate b (sampleParameterPolynomial g s)).totalDegree < base)
    (hReads : ChartMomentPacketReads q base (source.contents input source.depth) g s) :
    let W := 2 ^ q * 2 ^ q
    let retained := (m + 3) * W + (sampleFactorBound n d + 1) * W
    let S := chartMomentBank source q t b m n d base
    (∀ (test : SamplingRootTest m n d) (bit : Fin W),
      S.contents input S.depth (samplingThomTargetAddress q test bit.val) =
        polynomialPrefixBits (samplingChartWordHom q b base (samplingRootTestPolynomial g s
          test)) bit) ∧
    (∀ (query : Fin (sparseSturmQueryCount (sparseProjectionTestCount m n d) (sampleFactorBound n
      d))) (bit : Fin W),
      S.contents input S.depth (retained + (query.val * W + bit.val)) =
        polynomialPrefixBits (samplingChartWordHom q b base (samplingRootSparsePolynomial g s
          query)) bit) := by
  intro W retained S
  let raw := savedChartAtomGate q base n ((n + 1) * W)
  let T := samplingThomTestBank source q b m n d base raw (chartMomentCoordinate q)
    (chartMomentParameter q n m)
  have hTests (test : SamplingRootTest m n d) (bit : Fin W) :
      T.contents input T.depth (samplingThomTargetAddress q test bit.val) =
        polynomialPrefixBits (samplingChartWordHom q b base (samplingRootTestPolynomial g s
          test)) bit := by
    apply samplingThomTestBank_prefix hb hd hSpace hFactors hRows hCount hOrder hOrders input g s
      hDegree hParameter raw (chartMomentCoordinate q) (chartMomentParameter q n m)
    · intro row e he f hf j
      exact savedChartAtomGate_read hb hWhole g hFlat _ hReads.atoms row e f he hf j
    · intro slot j
      exact hReads.coordinates slot j
    · intro j
      exact hReads.parameter j
  obtain ⟨hKeep, hProd⟩ := samplingRootMomentProducts_prefix (source := T) input hSparse g s hTests
  refine ⟨?_, fun query bit => hProd query bit⟩
  intro test bit
  have hLoc : samplingThomTargetAddress q test bit.val < retained := by
    rcases test with order | test
    · apply Nat.add_lt_add_left
      exact block_address_lt order bit
    · let j := (samplingTargetOrdinal m).index test
      let k : Fin (m + 3) := ⟨j.val + 1, by have h := j.isLt; change j.val < m + 2 at h; omega⟩
      exact (block_address_lt k bit).trans_le (Nat.le_add_right _ _)
  exact (hKeep ⟨_, hLoc⟩).trans (hTests test bit)

end RelativizedClasses
