import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.ExponentMatch

/-! # A local directory for comparisons against canonical sparse records -/

namespace RelativizedClasses

open Complexity

/-- Polynomial-time tests for the validity and individual expected exponent bits of a query. -/
structure SturmExpectedExponentDirectory (expected : List Bool → SturmExpectedExponent) : Prop where
  valid : ∀ {shape : List Bool → List Bool} {query : List Bool → ℕ},
    shape ∈ FP → DirectoryNat query → FPPred (fun x => (expected (shape x)).valid (query x) = true)
  bit : ∀ {shape : List Bool → List Bool} {query bit : List Bool → ℕ},
    shape ∈ FP → DirectoryNat query → DirectoryNat bit →
      FPPred (fun x => (expected (shape x)).bit (query x) (bit x) = true)

/-- An exponent register address is computable in polynomial time from its compact shape, row and
bit index. -/
def SturmExponentAddress (address : List Bool → ℕ → ℕ → ℕ) : Prop :=
  ∀ {shape : List Bool → List Bool} {row bit : List Bool → ℕ},
    shape ∈ FP → DirectoryNat row → DirectoryNat bit →
      DirectoryNat (fun x => address (shape x) (row x) (bit x))

/-- The exponent matching schedule has a polynomial-time directory given the exponent addresses and
expected-bit tests. -/
theorem sturmExponentMatchDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q t c m : List Bool → ℕ} (hq : UnaryFn q) (ht : UnaryFn t) (hc : UnaryFn c)
      (hm : DirectoryNat m)
    {exponent : List Bool → ℕ → ℕ → ℕ} (hE : SturmExponentAddress exponent)
    {expected : List Bool → SturmExpectedExponent} (hX : SturmExpectedExponentDirectory expected) :
    LayerDirectory (fun x => sturmExponentMatch (S x) (q x) (t x) (c x) (m x) (exponent x)
      (expected x)) := by
  let qCap := DirectoryNat.twoPow hq
  let tCap := DirectoryNat.twoPow ht
  let cCap := DirectoryNat.twoPow hc
  let count := qCap.mul tCap
  let two := DirectoryNat.constant 2
  have hMismatch : LayerDirectory (fun x => sturmExponentMismatchFrame (S x) (q x) (t x) (c x)
      (m x) (exponent x) (expected x)) := by
    apply hS.routeInto ((balancedDisjunctionDirectory hc).replicate count)
    intro shape layer wire hs _ hw
    let C := cCap.comp hs
    let T := tCap.comp hs
    let k := hw.div C
    let b := hw.mod C
    let addr := hE hs (k.div T) b
    exact .branch (b.lt ((two.mul hm).comp hs))
      (.branch (hX.bit hs (k.mod T) b) (.neg addr) (.copy addr)) (DirectoryGate.constant false)
  exact hMismatch.routeInto (LayerDirectory.source count) fun hs _ hw =>
    .branch (hX.valid hs (hw.mod (tCap.comp hs))) (.neg (hw.mul (cCap.comp hs)))
      (DirectoryGate.constant false)

end RelativizedClasses
