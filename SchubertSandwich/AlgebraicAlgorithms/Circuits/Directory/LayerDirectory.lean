import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.Gate
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.DirectoryFP
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.CarriedRegisters
import SchubertSandwich.AlgebraicAlgorithms.Algebra.RepeatedSchedule

/-! # Compositional directory certificates for addressed layer schedules -/

namespace RelativizedClasses

open Complexity

/-- A router is given compact-parameter shape, layer and wire words. -/
def DirectoryRouter (router : List Bool → ℕ → ℕ → AddressedGate) : Prop :=
  ∀ {shape : List Bool → List Bool} {layer wire : List Bool → ℕ},
    shape ∈ FP → DirectoryNat layer → DirectoryNat wire →
      DirectoryGate (fun x => router (shape x) (layer x) (wire x))

/-- Dimensions and instructions of a family can be computed on compact addresses. -/
structure LayerDirectory (family : List Bool → LayerSchedule) : Prop where
  /-- Number of literal bits. -/
  literalCount : DirectoryNat (fun shape => (family shape).literalCount)
  /-- Number of output bits. -/
  resultCount : DirectoryNat (fun shape => (family shape).resultCount)
  /-- Number of gate layers. -/
  depth : DirectoryNat (fun shape => (family shape).depth)
  /-- Width of the shared register array. -/
  width : DirectoryNat (fun shape => (family shape).width)
  /-- The naturally addressed gate before restriction to the register array. -/
  router : DirectoryRouter (fun shape layer wire => (family shape).gate layer wire)

namespace LayerDirectory

/-- A source has no gate layers and uses exactly the stated dimension. -/
theorem source {W : List Bool → ℕ} (width : DirectoryNat W) :
    LayerDirectory (fun shape => bitSource (W shape)) :=
  ⟨width, width, DirectoryNat.constant 0, width,
    fun _ _ _ => DirectoryGate.constant false⟩

/-- Identity padding adds unused registers without changing the original gate values. -/
theorem zeroExtend {s : List Bool → LayerSchedule} (hs : LayerDirectory s)
    {W : List Bool → ℕ} (hw : DirectoryNat W)
    (bound : ∀ shape, (s shape).width ≤ W shape) :
    LayerDirectory (fun shape => (s shape).zeroExtend (W shape) (bound shape)) := by
  refine ⟨hs.literalCount, hs.resultCount, hs.depth, hw, ?_⟩
  intro shape layer wire hf hl hi
  let width := hs.width.comp hf
  exact .branch (hi.lt width) ((hs.router hf hl hi).inBlock width (DirectoryNat.constant 0))
    (DirectoryGate.constant false)

/-- A sequence of layers appended after a fixed prefix has a local directory. -/
theorem append {s : List Bool → LayerSchedule} (hs : LayerDirectory s)
    {extra result : List Bool → ℕ} (he : DirectoryNat extra) (hr : DirectoryNat result)
    (bound : ∀ shape, result shape ≤ (s shape).width) {tail : List Bool → ℕ → ℕ → AddressedGate}
    (ht : DirectoryRouter tail) :
    LayerDirectory (fun shape => (s shape).append (extra shape) (result shape) (bound shape)
      (tail shape)) := by
  refine ⟨hs.literalCount, hr, hs.depth.add he, hs.width, ?_⟩
  intro shape layer wire hf hl hi
  let depth := hs.depth.comp hf
  exact .branch (hl.lt depth) (hs.router hf hl hi) (ht hf (hl.sub depth) hi)

/-- The continuation copies only the designated output registers. -/
theorem holdResults {s : List Bool → LayerSchedule} (hs : LayerDirectory s)
    {extra : List Bool → ℕ} (he : DirectoryNat extra) :
    LayerDirectory (fun shape => (s shape).holdResults (extra shape)) :=
  hs.append he hs.resultCount (fun shape => (s shape).resultCount_le)
    (fun hf _ hi => .branch (hi.lt (hs.resultCount.comp hf)) (.copy hi) (DirectoryGate.constant
      false))

/-- A bank of independent copies needs only quotient and remainder of the wire address. -/
theorem replicate {s : List Bool → LayerSchedule} (hs : LayerDirectory s)
    {count : List Bool → ℕ} (hc : DirectoryNat count) :
    LayerDirectory (fun shape => (s shape).replicate (count shape)) := by
  let total := hc.mul hs.width
  refine ⟨total, total, hs.depth, total, ?_⟩
  intro shape layer wire hf hl hi
  let width := hs.width.comp hf
  exact (hs.router hf hl (hi.mod width)).inBlock width ((hi.div width).mul width)

/-- A routed composition adds one layer for the bridge and preserves both directories. -/
theorem routeInto {s t : List Bool → LayerSchedule} (hs : LayerDirectory s) (ht : LayerDirectory t)
    {route : List Bool → ℕ → AddressedGate}
    (hroute : DirectoryRouter (fun shape _ wire => route shape wire)) :
    LayerDirectory (fun shape => (s shape).routeInto (t shape) (route shape)) := by
  let W := fun shape => max (s shape).width (t shape).width
  let H := hs.width.max ht.width
  have hS := hs.zeroExtend H (fun shape => le_max_left (s shape).width (t shape).width)
  have hT := ht.zeroExtend H (fun shape => le_max_right (s shape).width (t shape).width)
  let tail : List Bool → ℕ → ℕ → AddressedGate := fun shape layer wire =>
    if layer = 0 then
      if wire < (t shape).literalCount then route shape wire else .constant false
    else ((t shape).zeroExtend (W shape) (le_max_right _ _)).gate (layer - 1) wire
  refine hS.append (tail := tail) ((DirectoryNat.constant 1).add ht.depth) ht.resultCount
    (fun shape => (t shape).resultCount_le.trans (le_max_right _ _)) ?_
  intro shape layer wire hf hl hi
  let first := hl.eq (DirectoryNat.constant 0)
  have setup := DirectoryGate.branch (hi.lt (ht.literalCount.comp hf))
    (hroute hf hl hi) (DirectoryGate.constant false)
  exact .branch first setup (hT.router hf (hl.sub (DirectoryNat.constant 1)) hi)

/-- A carried frame uses copies beyond the original register width. -/
theorem carryAlong {s : List Bool → LayerSchedule} (hs : LayerDirectory s)
    {extra : List Bool → ℕ} (he : DirectoryNat extra) :
    LayerDirectory (fun shape => (s shape).carryAlong (extra shape)) := by
  let W := hs.width.add he
  refine ⟨W, W, hs.depth, W, ?_⟩
  intro shape layer wire hf hl hi
  let width := hs.width.comp hf
  exact .branch (hi.lt width) ((hs.router hf hl hi).inBlock width (DirectoryNat.constant 0))
    (.copy hi)

/-- Each repeated stage uses the quotient as round index and the residue as its local layer. -/
theorem repeated {s seed : List Bool → LayerSchedule} (hs : LayerDirectory s)
    (hseed : LayerDirectory seed) {count : List Bool → ℕ} (hc : DirectoryNat count)
    (hwidth : ∀ shape, (seed shape).width = (s shape).width)
    {route : List Bool → ℕ → ℕ → AddressedGate} (hroute : DirectoryRouter route) :
    LayerDirectory (fun shape => repeatedSchedule (seed shape) (s shape) (count shape)
      (hwidth shape) (route shape)) := by
  refine hseed.append (hc.mul (hs.depth.add (DirectoryNat.constant 1))) hs.resultCount
    (fun shape => by rw [hwidth]; exact (s shape).resultCount_le) ?_
  intro shape layer wire hf hl hi
  let period := (hs.depth.comp hf).add (DirectoryNat.constant 1)
  let offset := hl.mod period
  have reset := DirectoryGate.branch (hi.lt (hs.literalCount.comp hf))
    (hroute hf (hl.div period) hi) (DirectoryGate.constant false)
  exact .branch (offset.eq (DirectoryNat.constant 0)) reset
    (hs.router hf (offset.sub (DirectoryNat.constant 1)) hi)

end LayerDirectory

end RelativizedClasses
