import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.SparseProducts.Exact
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.SparseProducts.ThomRoute

/-! # Exact sparse products of the real chart and Thom test families -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

/-- The sparse bank consumes the checked chart and derivative rows and keeps every original bit. -/
theorem samplingRootMomentProducts_prefix {source : LayerSchedule} {q t b m n d D base : ℕ}
    (input : Fin source.literalCount → Bool) (hFit : sparseSturmSupport D * 2 ≤ 2 ^ t)
    (g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ)) (s : SamplingShape m n d)
    (hRead : ∀ (test : SamplingRootTest m n d) (bit : Fin (2 ^ q * 2 ^ q)),
      source.contents input source.depth (samplingThomTargetAddress q test bit.val) =
        polynomialPrefixBits (samplingChartWordHom q b base (samplingRootTestPolynomial g s
          test)) bit) :
    let W := 2 ^ q * 2 ^ q
    let orders := sampleFactorBound n d + 1
    let retained := (m + 3) * W + orders * W
    let O := samplingSparseTestOrdinal m n d
    let tests := fun i : Fin O.size => samplingRootTestPolynomial g s (O.index.symm i)
    let S := samplingRootMomentProducts source q t m n d D
    (∀ i : Fin retained, S.contents input S.depth i.val = source.contents input source.depth
      i.val) ∧
    (∀ (query : Fin (sparseSturmQueryCount O.size D)) (bit : Fin W),
      S.contents input S.depth (retained + (query.val * W + bit.val)) =
        polynomialPrefixBits (samplingChartWordHom q b base
          (sparseSturmPolynomial tests (sparseSturmQueryAt O.size D query))) bit) := by
  intro W orders retained O tests S
  let read := source.contents input source.depth
  have hTest (i : Fin O.size) (bit : Fin W) :
      (samplingSparseTestRoute q m orders i.val bit.val).eval read =
        polynomialPrefixBits (samplingChartWordHom q b base (tests i)) bit := by
    let j := O.index.symm i
    have hi : (O.index j).val = i.val := congrArg Fin.val (O.index.apply_symm_apply i)
    rw [← hi, samplingSparseTestRoute_at]
    exact hRead j bit
  exact samplingSparseMomentProducts_prefix (D := D) (retained := retained) input hFit
    (samplingChartWordHom q b base) tests (samplingSparseTestRoute q m orders) hTest

end RelativizedClasses
