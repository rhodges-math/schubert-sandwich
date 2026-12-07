import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.SturmInputs

/-! # The raw parameter and each sparse query supply one packed row pair -/

namespace RelativizedClasses

open Complexity PolynomialSystems MvPolynomial

private abbrev W (q : ℕ) := 2 ^ q * 2 ^ q

/-- The zeroth Thom order contains the unmodified parameter. -/
def chartMomentParameterOffset (q m : ℕ) : ℕ := (m + 3) * W q

/-- Sparse products follow the original tests and the complete Thom prefix. -/
def chartMomentSparseOffset (q m n d query : ℕ) : ℕ :=
  (m + 3) * W q + (sampleFactorBound n d + 1) * W q + query * W q

/-- The Sturm input-row directory can read the parameter polynomial and a selected sparse query
directly from a chart moment bank. -/
theorem chartSturmSparseInputRows_directory {source : List Bool → LayerSchedule}
    (hs : LayerDirectory source) {q m n b d base count query : List Bool → ℕ}
    (hq : UnaryFn q) (hn : UnaryFn n) (hb : UnaryFn b) (hm : DirectoryNat m)
    (hd : DirectoryNat d) (hBase : DirectoryNat base) (hc : DirectoryNat count)
      (hj : DirectoryNat query) :
    LayerDirectory (fun x => chartSturmInputRows (source x) (q x) (base x) (b x) (count x)
      (chartMomentParameterOffset (q x) (m x)) (chartMomentSparseOffset (q x) (m x) (n x) (d x)
        (query x))) := by
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  let p := (hm.add (.constant 3)).mul W
  let r := ((DirectoryNat.sampleFactorBound_field hn hd).add (.constant 1)).mul W
  exact chartSturmInputRows_directory hs hq hBase hb hc p ((p.add r).add (hj.mul W))

/-- The parameter block of the chart moment bank stores the exact encoded sample parameter
polynomial. -/
theorem chartMomentParameter_prefix {q m n b d base : ℕ}
    {g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ)} {s : SamplingShape m n d}
    {read : ℕ → Bool}
    (h : ∀ (test : SamplingRootTest m n d) (bit : Fin (W q)),
      read (samplingThomTargetAddress q test bit.val) =
        polynomialPrefixBits (samplingChartWordHom q b base (samplingRootTestPolynomial g s
          test)) bit)
    (bit : Fin (W q)) :
    read (chartMomentParameterOffset q m + bit.val) =
      polynomialPrefixBits (samplingChartWordHom q b base (sampleParameterPolynomial g s)) bit := by
  have h₀ := h (.inl (0 : Fin (sampleFactorBound n d + 1))) bit
  simpa only [samplingThomTargetAddress, samplingRootTestPolynomial, Sum.elim_inl, Fin.val_zero,
    zero_mul, zero_add, Function.iterate_zero, id_eq, chartMomentParameterOffset] using h₀

/-- Both row sources are taken from the same chart. The output keeps all chart bits behind the two
rows. -/
theorem chartSturmSparseInputRows_reads {S : LayerSchedule} {q m n b d base count : ℕ}
    (hBase : 1 < base) (hRoom : base ^ (b + 1) ≤ 2 ^ q)
    (g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ)) (s : SamplingShape m n d)
    (query : Fin (sparseSturmQueryCount (sparseProjectionTestCount m n d) (sampleFactorBound n d)))
    (hp : (flattenUnivariate b (sampleParameterPolynomial g s)).totalDegree < base)
    (hg : (flattenUnivariate b (samplingRootSparsePolynomial g s query)).totalDegree < base)
    (input : Fin S.literalCount → Bool)
    (hThom : ∀ (test : SamplingRootTest m n d) (bit : Fin (W q)),
      S.contents input S.depth (samplingThomTargetAddress q test bit.val) =
        polynomialPrefixBits (samplingChartWordHom q b base (samplingRootTestPolynomial g s
          test)) bit)
    (hSparse : ∀ bit : Fin (W q), S.contents input S.depth
        ((m + 3) * W q + (sampleFactorBound n d + 1) * W q + (query.val * W q + bit.val)) =
      polynomialPrefixBits (samplingChartWordHom q b base (samplingRootSparsePolynomial g s
        query)) bit) :
    let T := chartSturmInputRows S q base b count (chartMomentParameterOffset q m)
      (chartMomentSparseOffset q m n d query.val)
    let a := SturmRowPrefixLayout.packed q count 0
    (a.shifted (sturmPackedRowWidth q count)).Reads q base count (T.contents input T.depth)
      (SymbolicSturmRow.ofPolynomial (sampleParameterPolynomial g s)) ∧
    a.Reads q base count (T.contents input T.depth)
      (SymbolicSturmRow.ofPolynomial (samplingRootSparsePolynomial g s query)) := by
  intro T a
  exact chartSturmInputRows_reads hBase hRoom (sampleParameterPolynomial g s)
    (samplingRootSparsePolynomial g s query) hp hg input (chartMomentParameter_prefix hThom)
    (fun bit => by
      simpa only [chartMomentSparseOffset, Nat.add_assoc] using hSparse bit)

end RelativizedClasses
