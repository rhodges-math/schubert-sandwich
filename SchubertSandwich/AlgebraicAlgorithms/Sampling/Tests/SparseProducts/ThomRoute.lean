import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.SparseProducts.Routing
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.TestBank.ThomTargets
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.OrdinalDirectory

/-! # Read derivative-first logical tests from the retained chart layout -/

namespace RelativizedClasses

open Complexity PolynomialSystems MvPolynomial

/-- The logical coordinates enumerate all derivatives and then the original chart tests. -/
def samplingSparseTestOrdinal (m n d : ℕ) : FiniteOrdinal (SamplingRootTest m n d) :=
  (FiniteOrdinal.fin (sampleFactorBound n d + 1)).sum (samplingTargetOrdinal m)

/-- The test ordinal combines the factor-derivative block with the sampling polynomials. -/
theorem samplingSparseTestOrdinal_size (m n d : ℕ) :
    (samplingSparseTestOrdinal m n d).size = (sampleFactorBound n d + 1) + (m + 2) := rfl

/-- A logical test moves to its existing physical location in the Thom or original bank. -/
def samplingSparseTestRoute (q m orders row bit : ℕ) : AddressedGate :=
  let W := 2 ^ q * 2 ^ q
  if row < orders then .copy ((m + 3) * W + (row * W + bit))
  else .copy (((row - orders) + 1) * W + bit)

/-- The ordinal and physical address functions agree for every logical test. -/
theorem samplingSparseTestRoute_at {m n d : ℕ} (q : ℕ) (target : SamplingRootTest m n d)
    (bit : ℕ) (read : ℕ → Bool) :
    (samplingSparseTestRoute q m (sampleFactorBound n d + 1)
      ((samplingSparseTestOrdinal m n d).index target).val bit).eval read =
      read (samplingThomTargetAddress q target bit) := by
  let orders := sampleFactorBound n d + 1
  rcases target with order | test
  · change (samplingSparseTestRoute q m orders order.val bit).eval read = _
    rw [samplingSparseTestRoute, ite_eq_left order.isLt, AddressedGate.eval,
      samplingThomTargetAddress]
  · let target := ((samplingTargetOrdinal m).index test).val
    change (samplingSparseTestRoute q m orders (orders + target) bit).eval read = _
    have h : ¬ orders + target < orders := by omega
    rw [samplingSparseTestRoute, ite_eq_right h, Nat.add_sub_cancel_left, AddressedGate.eval,
      samplingThomTargetAddress]

/-- Derivative-first logical routing uses arithmetic on the existing widths and counts. -/
theorem samplingSparseTestRoute_directory {q m orders : List Bool → ℕ}
    (hq : UnaryFn q) (hm : DirectoryNat m) (ho : DirectoryNat orders) :
    DirectoryRouter (fun x row bit => samplingSparseTestRoute (q x) (m x) (orders x) row bit) := by
  intro shape row bit hp hRow hBit
  let N := DirectoryNat.twoPow (hq.comp hp)
  let W := N.mul N
  let orders := ho.comp hp
  let R := ((hm.comp hp).add (.constant 3)).mul W
  exact .branch (hRow.lt orders)
    (.copy (R.add ((hRow.mul W).add hBit)))
    (.copy ((((hRow.sub orders).add (.constant 1)).mul W).add hBit))

/-- The root tests keep their prepared addresses while all sparse query words are appended. -/
abbrev samplingRootMomentProducts (source : LayerSchedule) (q t m n d D : ℕ) : LayerSchedule :=
  let orders := sampleFactorBound n d + 1
  let W := 2 ^ q * 2 ^ q
  let retained := (m + 3) * W + orders * W
  samplingSparseMomentProducts source q t (samplingSparseTestOrdinal m n d).size D retained
    (samplingSparseTestRoute q m orders)

/-- The real root-test order and retained width have a compact product-bank directory. -/
theorem samplingRootMomentProducts_directory {source : List Bool → LayerSchedule}
    {q t m n d D : List Bool → ℕ} (hs : LayerDirectory source) (hq : UnaryFn q) (ht : UnaryFn t)
    (hm : DirectoryNat m) (hn : UnaryFn n) (hd : DirectoryNat d) (hD : DirectoryNat D) :
    LayerDirectory (fun x => samplingRootMomentProducts (source x) (q x) (t x) (m x) (n x)
      (d x) (D x)) := by
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  let orders := (DirectoryNat.sampleFactorBound_field hn hd).add (.constant 1)
  have count : DirectoryNat (fun x => (samplingSparseTestOrdinal (m x) (n x) (d x)).size) :=
    (orders.add (hm.add (.constant 2))).congr fun x => (samplingSparseTestOrdinal_size (m x)
      (n x) (d x)).symm
  let retained := ((hm.add (.constant 3)).mul W).add (orders.mul W)
  exact samplingSparseMomentProducts_directory
    (test := fun x => samplingSparseTestRoute (q x) (m x) (sampleFactorBound (n x) (d x) + 1))
    hs hq ht count hD retained (samplingSparseTestRoute_directory hq hm orders)

end RelativizedClasses
