import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.OriginalGramProj
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.OriginalChartCoeff
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.GramCapacityDir
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.CapacitySampling
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.LayerSelect

/-! # A decoded original projection address selects its exact chart circuit -/

namespace RelativizedClasses

open Complexity PolynomialSystems MvPolynomial

private abbrev Wd (q : ℕ) := 2 ^ q * 2 ^ q

/-- The original chart tests follow the parameter at slot zero. -/
def originalChartTestOffset (q target : ℕ) : ℕ := (target + 1) * Wd q

/-- Exactly one of the parameter, test, or Gram coefficient circuits is emitted. -/
def originalChartWorker (S : LayerSchedule) (q b m base rowCount width : ℕ)
    (f : SamplingProjectionFields) : LayerSchedule :=
  let p := chartMomentParameterOffset q m
  let g := originalChartTestOffset q f.target
  if f.tag = 0 then originalChartCoefficient S q base b p f.coefficient
  else if f.tag = 1 then originalChartCoefficient S q base b g f.coefficient
  else
    let A := chartSturmInputRows S q base b rowCount p g
    originalGramProjection A q b base rowCount f.orderA f.orderB f.coefficient width

/-- The circuit for an original chart projection address has a polynomial-time directory. -/
theorem originalChartWorker_directory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q b m base count width : List Bool → ℕ} (hq : UnaryFn q) (hb : UnaryFn b)
    (hm : DirectoryNat m) (hBase : DirectoryNat base) (hc : DirectoryNat count)
    (hw : DirectoryNat width) {f : List Bool → SamplingProjectionFields}
    (hf : SamplingProjectionDirectory f) :
    LayerDirectory (fun x => originalChartWorker (S x) (q x) (b x) (m x) (base x)
      (count x) (width x) (f x)) := by
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  let p := (hm.add (.constant 3)).mul W
  let g := (hf.target.add (.constant 1)).mul W
  let A := chartSturmInputRows_directory hS hq hBase hb hc p g
  exact LayerDirectory.ite (hf.tag.eq (.constant 0))
    (originalChartCoefficient_directory hS hq hBase hb p hf.coefficient)
    (LayerDirectory.ite (hf.tag.eq (.constant 1))
      (originalChartCoefficient_directory hS hq hBase hb g hf.coefficient)
      (originalGramProjection_directory A hq hb hBase hc hf.orderA hf.orderB hf.coefficient hw))

/-- The original chart circuit consumes exactly the source schedule's literals. -/
theorem originalChartWorker_literalCount (S : LayerSchedule) (q b m base count width : ℕ)
    (f : SamplingProjectionFields) :
    (originalChartWorker S q b m base count width f).literalCount = S.literalCount := by
  unfold originalChartWorker
  split <;> try rfl
  split <;> rfl

/-- The original chart circuit returns one packed polynomial prefix. -/
theorem originalChartWorker_resultCount (S : LayerSchedule) (q b m base count width : ℕ)
    (f : SamplingProjectionFields) :
    (originalChartWorker S q b m base count width f).resultCount = Wd q := by
  unfold originalChartWorker
  split <;> try rfl
  split <;> rfl

/-- The readback relation is shared by the original and augmented chart circuits. -/
def OriginalChartRead {q b m n d : ℕ} (base : ℕ)
    (g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ)) (s : SamplingShape m n d)
    (read : ℕ → Bool) : Prop :=
  ∀ test : SamplingRootTest m n d, ∀ bit : Fin (Wd q),
    read (samplingThomTargetAddress q test bit.val) =
      polynomialPrefixBits (samplingChartWordHom q b base (samplingRootTestPolynomial g s test)) bit

end RelativizedClasses
