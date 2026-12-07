import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.TestBank.ThomRead
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.TestBank.Read
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.RootTestFamily

/-! # Address the logical root tests in the appended physical bank -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

/-- A logical root test reads either an appended derivative or a preserved chart-test row. -/
def samplingThomTargetAddress {m n d : ℕ} (q : ℕ) (t : SamplingRootTest m n d) (bit : ℕ) : ℕ :=
  let W := 2 ^ q * 2 ^ q
  match t with
  | .inl order => (m + 3) * W + (order.val * W + bit)
  | .inr test => (((samplingTargetOrdinal m).index test).val + 1) * W + bit

/-- Appending the derivative bank yields all the exact tests used to name chart roots. -/
theorem samplingThomBank_rootTest {source : LayerSchedule} {q b m n d base : ℕ}
    (hb : 1 < base) (hCount : base ^ (b + 1) ≤ 2 ^ q) (hOrders : sampleFactorBound n d + 1 ≤ 2 ^ q)
    (input : Fin source.literalCount → Bool)
    (g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ)) (s : SamplingShape m n d)
    (hp : (flattenUnivariate b (sampleParameterPolynomial g s)).totalDegree < base)
    (hParam : ∀ bit : Fin (2 ^ q * 2 ^ q), source.contents input source.depth bit.val =
      polynomialPrefixBits (samplingChartWordHom q b base (sampleParameterPolynomial g s)) bit)
    (hTests : ∀ (t : SamplingTestTarget m) (bit : Fin (2 ^ q * 2 ^ q)), source.contents input
      source.depth
        ((((samplingTargetOrdinal m).index t).val + 1) * (2 ^ q * 2 ^ q) + bit.val) =
      polynomialPrefixBits (samplingChartWordHom q b base (samplingTestPolynomial g s t)) bit)
    (t : SamplingRootTest m n d) (bit : Fin (2 ^ q * 2 ^ q)) :
    let W := 2 ^ q * 2 ^ q
    let S := samplingThomBank source q (base ^ (b + 1)) base (sampleFactorBound n d + 1)
      ((m + 3) * W) 0
    S.contents input S.depth (samplingThomTargetAddress q t bit.val) =
      polynomialPrefixBits (samplingChartWordHom q b base (samplingRootTestPolynomial g s
        t)) bit := by
  intro W S
  let p := sampleParameterPolynomial g s
  have hP (bit : Fin W) : source.contents input source.depth (0 + bit.val) =
      polynomialPrefixBits (radixWordPolynomial (q := q) base (flattenUnivariate b p)) bit := by
    rw [Nat.zero_add]
    exact hParam bit
  obtain ⟨hKeep, hThom⟩ := samplingThomBank_prefix (retained := (m + 3) * W) hb p hp hCount
    hOrders input hP
  rcases t with order | test
  · exact hThom order bit
  · let offset := ((samplingTargetOrdinal m).index test).val + 1
    have hs : ((samplingTargetOrdinal m).index test).val < m + 2 := ((samplingTargetOrdinal
      m).index test).isLt
    let row : Fin (m + 3) := ⟨offset, by dsimp only [offset]; omega⟩
    let loc : Fin ((m + 3) * W) := ⟨row.val * W + bit.val, block_address_lt row bit⟩
    exact (hKeep loc).trans (hTests test bit)

end RelativizedClasses
