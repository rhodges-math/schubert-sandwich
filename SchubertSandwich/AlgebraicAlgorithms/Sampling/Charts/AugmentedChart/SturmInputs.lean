import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.MomentRead
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedInitialRows
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedFlattenBounds
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedArithmetic

/-! # Take the two symbolic Sturm rows from the same projected chart -/

namespace RelativizedClasses

open Complexity PolynomialSystems MvPolynomial

/-- The test row precedes the parameter row and both retain the original register frame. -/
abbrev chartSturmInputRows (source : LayerSchedule) (q base vars count parameter test : ℕ) :
    LayerSchedule :=
  let S := sturmUnflattenRow source q base vars count parameter
  sturmUnflattenRow S q base vars count (sturmPackedRowWidth q count + test)

/-- Packing the parameter and test polynomials into Sturm rows has a polynomial-time directory. -/
theorem chartSturmInputRows_directory {source : List Bool → LayerSchedule}
    (hs : LayerDirectory source) {q base vars count parameter test : List Bool → ℕ}
    (hq : UnaryFn q) (hb : DirectoryNat base) (hv : UnaryFn vars)
    (hc : DirectoryNat count) (hp : DirectoryNat parameter) (ht : DirectoryNat test) :
    LayerDirectory (fun x => chartSturmInputRows (source x)
      (q x) (base x) (vars x) (count x) (parameter x) (test x)) := by
  let N := DirectoryNat.twoPow hq
  let size := (hc.add (.constant 1)).mul (N.mul N)
  let H := sturmUnflattenRow_directory hs hq hb hv hc hp
  exact sturmUnflattenRow_directory H hq hb hv hc (size.add ht)

/-- Given exact flattened prefixes and fitted degrees, the two output rows read the test and
parameter polynomials with unit denominators. -/
theorem chartSturmInputRows_reads {source : LayerSchedule} {q base vars count parameter test : ℕ}
    (hb : 1 < base) (hRoom : base ^ (vars + 1) ≤ 2 ^ q)
    (p g : Polynomial (MvPolynomial (Fin vars) ℤ))
    (hp : (flattenUnivariate vars p).totalDegree < base) (hg : (flattenUnivariate vars
      g).totalDegree < base)
    (input : Fin source.literalCount → Bool)
    (hP : ∀ bit : Fin (2 ^ q * 2 ^ q), source.contents input source.depth (parameter + bit.val) =
      polynomialPrefixBits (samplingChartWordHom q vars base p) bit)
    (hG : ∀ bit : Fin (2 ^ q * 2 ^ q), source.contents input source.depth (test + bit.val) =
      polynomialPrefixBits (samplingChartWordHom q vars base g) bit) :
    let S := chartSturmInputRows source q base vars count parameter test
    let a := SturmRowPrefixLayout.packed q count 0
    (a.shifted (sturmPackedRowWidth q count)).Reads q base count (S.contents input S.depth)
      (SymbolicSturmRow.ofPolynomial p) ∧
    a.Reads q base count (S.contents input S.depth) (SymbolicSturmRow.ofPolynomial g) := by
  intro S a
  let A := sturmUnflattenRow source q base vars count parameter
  obtain ⟨hPDegree, hPCoeff⟩ := flattenUnivariate_degree_bounds p
  obtain ⟨hGDegree, hGCoeff⟩ := flattenUnivariate_degree_bounds g
  have hParam := sturmUnflattenRow_reads (source := source) (count := count) hb hRoom p hp
    (hPDegree.trans_lt hp) (fun i => (hPCoeff i).trans_lt hp) input hP
  have hTest (bit : Fin (2 ^ q * 2 ^ q)) :
      A.contents input A.depth (sturmPackedRowWidth q count + test + bit.val) =
        polynomialPrefixBits (samplingChartWordHom q vars base g) bit := by
    rw [Nat.add_assoc]
    exact (sturmUnflattenRow_retained input (test + bit.val)).trans (hG bit)
  refine ⟨hParam.shifted ?_, sturmUnflattenRow_reads (source := A) (count := count) hb hRoom g hg
    (hGDegree.trans_lt hg) (fun i => (hGCoeff i).trans_lt hg) input hTest⟩
  intro k
  exact sturmUnflattenRow_retained (source := A) input k

end RelativizedClasses
