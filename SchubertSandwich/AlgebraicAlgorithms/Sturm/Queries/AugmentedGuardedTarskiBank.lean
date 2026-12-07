import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.EndpointAddress.Start
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.GuardedCompactTarskiWordBank

/-! # A chart bank addresses exactly the appended sparse queries -/

namespace RelativizedClasses

open PolynomialSystems

/-- Count the sparse Tarski queries for a chart from its projection tests and factor bound. -/
abbrev augmentedSturmChartQueryCount (m n d : ℕ) : ℕ :=
  sparseSturmQueryCount (sparseProjectionTestCount m n d) (sampleFactorBound n d)

/-- A binary index for every sparse query fits in this many bits. -/
abbrev augmentedSturmChartQueryExponent (m n d : ℕ) : ℕ :=
  (augmentedSturmChartQueryCount m n d).size

/-- The sparse chart query count fits the reserved power-of-two bank. -/
theorem augmentedSturmChartQueryCount_le (m n d : ℕ) :
    augmentedSturmChartQueryCount m n d ≤ 2 ^ augmentedSturmChartQueryExponent m n d :=
  (Nat.size_le.mp le_rfl).le

/-- Run the guarded Tarski word bank at the endpoint-column address of the specified chart. -/
abbrev augmentedSturmChartRawWordBank (S : LayerSchedule) (m n d q t rowStart chart : ℕ)
    : LayerSchedule :=
  let e := samplingTarskiAddressExponent n d
  let columnStart := samplingAugmentedSturmStart m n d chart
  sturmGuardedCompactTarskiWordBank S e q t rowStart columnStart
    (fun query => sturmEndpointAddressColumns e (columnStart query))

/-- Word positions outside the chart's sparse query count are filled with zeros. -/
def augmentedSturmChartWordRoute (q count wire : ℕ) : AddressedGate :=
  if wire / 2 ^ q < count then .copy wire else .constant false

/-- The degree exponent comes from the chart; the signed word exponent is independent. -/
def augmentedSturmChartWordBank (S : LayerSchedule) (m n d q t rowStart chart : ℕ)
    : LayerSchedule :=
  (augmentedSturmChartRawWordBank S m n d q t rowStart chart).routeInto
    (bitSource (2 ^ t * 2 ^ q)) (augmentedSturmChartWordRoute q (augmentedSturmChartQueryCount
      m n d))

/-- An active query returns its raw bank bits, and every padded query word is zero. -/
theorem augmentedSturmChartWordBank_read (S : LayerSchedule) (m n d q t rowStart chart : ℕ)
    (input : Fin S.literalCount → Bool) (query : Fin (2 ^ t)) (bit : Fin (2 ^ q)) :
    let W := augmentedSturmChartRawWordBank S m n d q t rowStart chart
    let T := augmentedSturmChartWordBank S m n d q t rowStart chart
    T.contents input T.depth (query.val * 2 ^ q + bit.val) =
      if query.val < augmentedSturmChartQueryCount m n d then
        W.contents input W.depth (query.val * 2 ^ q + bit.val)
      else false := by
  intro W T
  let i : Fin (2 ^ t * 2 ^ q) := ⟨query.val * 2 ^ q + bit.val, block_address_lt query bit⟩
  have hRoute := LayerSchedule.routeInto_contents W (bitSource (2 ^ t * 2 ^ q))
    (augmentedSturmChartWordRoute q (augmentedSturmChartQueryCount m n d)) input
  refine (congrFun hRoute i.val).trans ((bitSource_contents _ i).trans ?_)
  have hIndex : i.val / 2 ^ q = query.val := block_address_div query bit
  rw [augmentedSturmChartWordRoute, hIndex]
  by_cases h : query.val < augmentedSturmChartQueryCount m n d
  · simp only [h, ite_true, AddressedGate.eval]
    rfl
  · simp only [h, ite_false, AddressedGate.eval]

/-- Masking padded chart queries adds exactly one layer to the raw word bank. -/
theorem augmentedSturmChartWordBank_depth (S : LayerSchedule) (m n d q t rowStart chart : ℕ) :
    (augmentedSturmChartWordBank S m n d q t rowStart chart).depth =
      (augmentedSturmChartRawWordBank S m n d q t rowStart chart).depth + 1 := rfl

end RelativizedClasses
