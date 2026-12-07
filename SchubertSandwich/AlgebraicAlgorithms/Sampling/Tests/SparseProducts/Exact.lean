import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.SparseProducts.Read
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.SparseProducts.Factors
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.TernarySturm

/-! # The exact sparse Sturm polynomial at every physical query slot -/

namespace RelativizedClasses

open PolynomialSystems
open scoped Polynomial BigOperators

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private theorem samplingSparseWord_query {m D : ℕ} (i : Fin (sparseSturmQueryCount m D)) :
    sparseSturmQueryAt m D i = sparseSturmQueryEquiv m D (samplingSparseWord m D i) := by
  rfl

private theorem samplingSparseProduct_map {K : Type*} [CommRing K] {q m count : ℕ}
    (F : Polynomial K →+* (Word q)[X]) (tests : Fin m → Polynomial K)
    (word : Fin count → TernaryQuerySlot m) :
    sparseTernaryQueryProduct (fun i => F (tests i)) word = F (sparseTernaryQueryProduct
      tests word) := by
  rw [sparseTernaryQueryProduct, sparseTernaryQueryProduct, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rcases word j with _ | ⟨i, flag⟩
  · simp [sparseTernarySlotFactor]
  · cases flag <;> simp [sparseTernarySlotFactor]

/-- All sparse product words are exact in the chosen polynomial representation. -/
theorem samplingSparseMomentProducts_prefix {K : Type*} [CommRing K] {source : LayerSchedule}
    {q t m D retained : ℕ} (input : Fin source.literalCount → Bool)
    (hFit : sparseSturmSupport D * 2 ≤ 2 ^ t) (F : Polynomial K →+* (Word q)[X])
    (tests : Fin m → Polynomial K) (test : ℕ → ℕ → AddressedGate)
    (hTest : ∀ (i : Fin m) (bit : Fin (2 ^ q * 2 ^ q)),
      (test i.val bit.val).eval (source.contents input source.depth) = polynomialPrefixBits (F
        (tests i)) bit) :
    let W := 2 ^ q * 2 ^ q
    let count := sparseSturmQueryCount m D
    let S := samplingSparseMomentProducts source q t m D retained test
    (∀ i : Fin retained, S.contents input S.depth i.val = source.contents input source.depth
      i.val) ∧
    (∀ (i : Fin count) (bit : Fin W), S.contents input S.depth (retained + (i.val * W + bit.val)) =
      polynomialPrefixBits (F (sparseSturmPolynomial tests (sparseSturmQueryAt m D i))) bit) := by
  let count := sparseSturmQueryCount m D
  let samples := fun i => F (tests i)
  let values (i j : ℕ) : (Word q)[X] :=
    if hi : i < count then samplingSparseFactorPolynomial samples ⟨i, hi⟩ j else 1
  have hFactor (i : Fin count) (j : Fin (2 ^ t)) (bit : Fin (2 ^ q * 2 ^ q)) :
      (samplingSparseMomentFactor m D test i.val j.val bit.val).eval (source.contents input
        source.depth) =
        polynomialPrefixBits (values i.val j.val) bit := by
    simpa only [values, dite_eq_left i.isLt] using
      samplingSparseMomentFactor_bit (D := D) test _ samples hTest i j bit
  obtain ⟨hKeep, hOut⟩ := samplingSparseProducts_contents
    (q := q) (t := t) (queries := count) (retained := retained)
    (factor := samplingSparseMomentFactor m D test) input values hFactor
  refine ⟨hKeep, fun i bit => (hOut i bit).trans ?_⟩
  have hValues : (∏ j ∈ Finset.range (2 ^ t), values i.val j) =
      ∏ j ∈ Finset.range (2 ^ t), samplingSparseFactorPolynomial samples i j := by
    apply Finset.prod_congr rfl
    intro j _
    have hi : i.val < count := i.isLt
    simp only [values, dite_eq_left hi]
  rw [hValues, samplingSparseFactorPolynomial_prod samples i hFit, samplingSparseWord_query,
    sparseSturmPolynomial_eq_slotProduct, samplingSparseProduct_map]

end RelativizedClasses
