import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.DensePolyProductBank
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks

/-! # Parallel sparse polynomial products with retained input columns -/

namespace RelativizedClasses

open Complexity

/-- Each factor address can depend on the query and factor slots. -/
def SamplingSparseFactorDirectory (factor : List Bool → ℕ → ℕ → ℕ → AddressedGate) : Prop :=
  ∀ {shape : List Bool → List Bool} {query slot bit : List Bool → ℕ}, shape ∈ FP →
    DirectoryNat query → DirectoryNat slot → DirectoryNat bit →
    DirectoryGate (fun x => factor (shape x) (query x) (slot x) (bit x))

/-- Each query gets a balanced product circuit. -/
abbrev samplingSparseProductFamily (q t queries : ℕ) : LayerSchedule :=
  (densePolynomialProductBank q t).replicate queries

/-- Put one factor word into the leading prefix of its convolution block. -/
def samplingSparseProductLoad (q t : ℕ) (factor : ℕ → ℕ → ℕ → AddressedGate)
    (wire : ℕ) : AddressedGate :=
  let width := (densePolynomialProductBank q t).width
  let stride := (convolutionSeparated q).width
  let localWire := wire % width
  let bit := localWire % stride
  if bit < 2 ^ q * 2 ^ q then factor (wire / width) (localWire / stride) bit
  else .constant false

/-- Keep all designated original columns at their addresses and compact the products after them. -/
def samplingSparseProductGather (q t queries retained wire : ℕ) : AddressedGate :=
  let W := 2 ^ q * 2 ^ q
  if wire < retained then .copy ((samplingSparseProductFamily q t queries).width + wire)
  else
    let localWire := wire - retained
    .copy (localWire / W * (densePolynomialProductBank q t).width + localWire % W)

/-- The product bank appends one contiguous polynomial prefix per query. -/
abbrev samplingSparseProducts (source : LayerSchedule) (q t queries retained : ℕ)
    (factor : ℕ → ℕ → ℕ → AddressedGate) : LayerSchedule :=
  let F := samplingSparseProductFamily q t queries
  let frame := source.routeInto (F.carryAlong retained)
    (F.carryRoute (samplingSparseProductLoad q t factor) AddressedGate.copy)
  frame.routeInto (bitSource (retained + queries * (2 ^ q * 2 ^ q)))
    (samplingSparseProductGather q t queries retained)

/-- The parallel product tree and both routing layers have a compact directory. -/
theorem samplingSparseProducts_directory {source : List Bool → LayerSchedule}
    {q t queries retained : List Bool → ℕ} {factor : List Bool → ℕ → ℕ → ℕ → AddressedGate}
    (hs : LayerDirectory source) (hq : UnaryFn q) (ht : UnaryFn t)
    (hn : DirectoryNat queries) (hr : DirectoryNat retained) (hf : SamplingSparseFactorDirectory
      factor) :
    LayerDirectory (fun x => samplingSparseProducts (source x) (q x) (t x) (queries x)
      (retained x) (factor x)) := by
  let n := DirectoryNat.twoPow hq
  let W := n.mul n
  let worker := densePolynomialProductBankDirectory hq ht
  let family := worker.replicate hn
  have hIn : DirectoryRouter (fun x _ wire => samplingSparseProductLoad (q x) (t x) (factor
    x) wire) := by
    intro shape _ wire hp _ hw
    let width := worker.width.comp hp
    let stride := (convolutionSeparatedDirectory hq).width.comp hp
    let localWire := hw.mod width
    let bit := localWire.mod stride
    exact .branch (bit.lt (W.comp hp)) (hf hp (hw.div width) (localWire.div stride) bit)
      (.constant false)
  let frame := hs.routeCarryAlong family hr
    (core := fun x => samplingSparseProductLoad (q x) (t x) (factor x))
    (hold := fun _ => AddressedGate.copy) hIn (fun _ _ hw => .copy hw)
  apply frame.routeInto (LayerDirectory.source (hr.add (hn.mul W)))
  intro shape _ wire hp _ hw
  let p := hr.comp hp
  let w := W.comp hp
  let i := hw.sub p
  exact .branch (hw.lt p) (.copy ((family.width.comp hp).add hw))
    (.copy (((i.div w).mul (worker.width.comp hp)).add (i.mod w)))

end RelativizedClasses
