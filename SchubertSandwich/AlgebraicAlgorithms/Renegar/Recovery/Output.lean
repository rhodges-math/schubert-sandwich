import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.Tables
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.ReadBranch.Guards
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Fraction.SumSchedule
import SchubertSandwich.AlgebraicAlgorithms.Algebra.ThomSignLookup
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.ProductDirectory

/-! # Count the realized chart rows, trim their payloads and retain the source frame -/

namespace RelativizedClasses

open Complexity PolynomialSystems MvPolynomial Polynomial

/-- Every sampled root has a different derivative-first sign vector. -/
theorem samplingRecoveredProfile_injective {m n d : ℕ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {s : SamplingShape m n d} :
    Function.Injective (fun (x : (sampleParameterPolynomial g s).roots.toFinset) j =>
      samplingRecoveredRootSigns g s x.val ((samplingSparseTestOrdinal m n d).index.symm j)) := by
  intro x y h
  let p := sampleParameterPolynomial g s
  have hx : x.val ∈ p.roots := Multiset.mem_toFinset.mp x.property
  have hy : y.val ∈ p.roots := Multiset.mem_toFinset.mp y.property
  have hp : p ≠ 0 := by
    intro h0
    simp [h0] at hx
  apply Subtype.ext
  apply (rootThomCode_eq_iff hp (sampleParameterPolynomial_degree_le g s)
    ((mem_roots hp).mp hx) ((mem_roots hp).mp hy)).mp
  funext j
  let ord := samplingSparseTestOrdinal m n d
  have hj := congrFun h (ord.index (.inl j))
  change samplingRecoveredRootSigns g s x.val (ord.index.symm (ord.index (.inl j))) =
    samplingRecoveredRootSigns g s y.val (ord.index.symm (ord.index (.inl j))) at hj
  rw [ord.index.symm_apply_apply] at hj
  exact hj

/-- The compressed table size is the number of distinct real roots of the chart parameter. -/
theorem samplingCompressedChartSize_eq {m n d : ℕ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {s : SamplingShape m n d}
    (T : CompressedSignTable (fun x : (sampleParameterPolynomial g s).roots.toFinset =>
      fun j => samplingRecoveredRootSigns g s x.val ((samplingSparseTestOrdinal m n
        d).index.symm j))) :
    T.size = (sampleParameterPolynomial g s).roots.toFinset.card := by
  have hinj : Function.Injective T.label := by
    intro x y h
    apply samplingRecoveredProfile_injective (g := g) (s := s)
    exact (T.label_spec x).symm.trans ((congrArg T.pattern h).trans (T.label_spec y))
  simpa only [Fintype.card_fin, Fintype.card_coe] using
    (Fintype.card_congr (Equiv.ofBijective T.label ⟨hinj, T.label_surjective⟩)).symm

/-- A zero-padded low word for each activity bit from the clipped root table. -/
def recoveryChartCountRoute (q capacity stride start wire : ℕ) : AddressedGate :=
  let W := (carryAdderSchedule q).width
  let row := wire / W
  if row < capacity ∧ wire % W = 0 then .copy (start + row * stride) else .constant false

/-- Sum the chart row activity flags in a word while retaining the original rows. -/
abbrev recoveryChartCountFrame (S : LayerSchedule) (q capacity stride start : ℕ) : LayerSchedule :=
  let W := wordSumSchedule q
  S.routeInto (W.carryAlong S.width) (W.carryRoute (recoveryChartCountRoute q capacity stride start)
    AddressedGate.copy)

/-- Route the root count first, then the tightly packed chart rows and finally the retained source
registers. -/
def recoveryChartOutputRoute (q capacity tests stride start wire : ℕ) : AddressedGate :=
  let width := 1 + 2 * tests
  if wire < 2 ^ q then .copy wire
  else
    let k := wire - 2 ^ q
    let W := (wordSumSchedule q).width
    if k < capacity * width then .copy (W + (start + (k / width) * stride + k % width))
    else .copy (W + (k - capacity * width))

/-- The count word comes first, followed by clipped chart rows and the entire previous register
frame. -/
abbrev recoveryChartOutput (S : LayerSchedule) (q capacity tests stride start : ℕ)
    : LayerSchedule :=
  (recoveryChartCountFrame S q capacity stride start).routeInto
    (bitSource (2 ^ q + capacity * (1 + 2 * tests) + S.width))
    (recoveryChartOutputRoute q capacity tests stride start)

/-- The chart count schedule has a polynomial-time directory from the row capacity, stride and
start. -/
theorem recoveryChartCountFrameDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q capacity stride start : List Bool → ℕ} (hq : UnaryFn q)
    (hCapacity : DirectoryNat capacity) (hStride : DirectoryNat stride) (hStart : DirectoryNat
      start) :
    LayerDirectory (fun x => recoveryChartCountFrame (S x) (q x) (capacity x) (stride x)
      (start x)) := by
  apply hS.routeCarryAlong (wordSumDirectory hq) hS.width
  · intro shape layer wire hs _ hw
    let W := (carryAdderDirectory hq).width.comp hs
    let row := hw.div W
    exact .branch ((row.lt (hCapacity.comp hs)).and ((hw.mod W).eq (.constant 0)))
      (.copy ((hStart.comp hs).add (row.mul (hStride.comp hs)))) (.constant false)
  · exact fun _ _ hw => .copy hw

/-- The schedule formatting the chart count, rows and retained source has a polynomial-time
directory. -/
theorem recoveryChartOutputDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q capacity tests stride start : List Bool → ℕ} (hq : UnaryFn q)
    (hCapacity : DirectoryNat capacity) (hTests : DirectoryNat tests)
    (hStride : DirectoryNat stride) (hStart : DirectoryNat start) :
    LayerDirectory (fun x => recoveryChartOutput (S x) (q x) (capacity x) (tests x) (stride x)
      (start x)) := by
  let F := recoveryChartCountFrameDirectory hS hq hCapacity hStride hStart
  let N := DirectoryNat.twoPow hq
  let width := (DirectoryNat.constant 1).add ((DirectoryNat.constant 2).mul hTests)
  let length := hCapacity.mul width
  apply F.routeInto (LayerDirectory.source ((N.add length).add hS.width))
  intro shape layer wire hs _ hw
  let n := N.comp hs
  let k := hw.sub n
  let W := (wordSumDirectory hq).width.comp hs
  let w := width.comp hs
  let l := length.comp hs
  exact .branch (hw.lt n) (.copy hw)
    (.branch (k.lt l) (.copy (W.add (((hStart.comp hs).add ((k.div w).mul (hStride.comp hs))).add
      (k.mod w))))
      (.copy (W.add (k.sub l))))

end RelativizedClasses
