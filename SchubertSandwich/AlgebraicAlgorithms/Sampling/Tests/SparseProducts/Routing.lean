import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.SparseProducts.Layout
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.TernaryDigits
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.BoundedUnaryAddress

/-! # Sparse Sturm product factors from coordinate-first address digits -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Padding has no copies, and the last bit of an occupied digit gives one or two copies. -/
def samplingSparseCopies (digit : ℕ) : ℕ :=
  if digit = 0 then 0 else (digit - 1) % 2 + 1

/-- Reserve two factor positions per query slot. Unused positions load the polynomial one. -/
def samplingSparseMomentFactor (m D : ℕ) (test : ℕ → ℕ → AddressedGate)
    (query factor bit : ℕ) : AddressedGate :=
  let K := sparseSturmSupport D
  let slot := min K (factor / 2)
  let digit := sparseTernaryNumericDigit m K query slot
  if factor < K * 2 ∧ factor % 2 < samplingSparseCopies digit then test ((digit - 1) / 2) bit
  else .constant (decide (bit = 0))

/-- Append all the polynomial products of the sparse query family. -/
abbrev samplingSparseMomentProducts (source : LayerSchedule) (q t m D retained : ℕ)
    (test : ℕ → ℕ → AddressedGate) : LayerSchedule :=
  samplingSparseProducts source q t (sparseSturmQueryCount m D) retained (samplingSparseMomentFactor
    m D test)

/-- The decoder uses the bounded unary slot to read one mixed-radix digit. -/
theorem samplingSparseMomentFactor_directory {m D : List Bool → ℕ}
    {test : List Bool → ℕ → ℕ → AddressedGate} (hm : DirectoryNat m) (hD : DirectoryNat D)
    (hTest : DirectoryRouter test) :
    SamplingSparseFactorDirectory (fun x => samplingSparseMomentFactor (m x) (D x) (test x)) := by
  intro shape query factor bit hp hQuery hFactor hBit
  let two := DirectoryNat.constant 2
  let one := DirectoryNat.constant 1
  let K := sparseSturmSupport_unary (hD.comp hp)
  let slot := DirectoryNat.minUnary K (hFactor.div two)
  let digit := sparseTernaryNumericDigit_directory (hm.comp hp) K hQuery slot
  let index := digit.sub one
  let copies := DirectoryNat.branch (digit.eq (.constant 0)) (.constant 0) ((index.mod two).add one)
  exact .branch ((hFactor.lt ((DirectoryNat.ofUnary K).mul two)).and ((hFactor.mod two).lt copies))
    (hTest hp (index.div two) hBit) (.test (hBit.eq (.constant 0)))

/-- The sparse moment bank combines the query decoder and balanced convolution directories. -/
theorem samplingSparseMomentProducts_directory {source : List Bool → LayerSchedule}
    {q t m D retained : List Bool → ℕ} {test : List Bool → ℕ → ℕ → AddressedGate}
    (hs : LayerDirectory source) (hq : UnaryFn q) (ht : UnaryFn t)
    (hm : DirectoryNat m) (hD : DirectoryNat D) (hr : DirectoryNat retained) (hTest
      : DirectoryRouter test) :
    LayerDirectory (fun x => samplingSparseMomentProducts (source x) (q x) (t x) (m x) (D x)
      (retained x) (test x)) :=
  samplingSparseProducts_directory (factor := fun x => samplingSparseMomentFactor (m x)
    (D x) (test x))
    hs hq ht (sparseSturmQueryCount_directory hm hD) hr (samplingSparseMomentFactor_directory
      hm hD hTest)

end RelativizedClasses
