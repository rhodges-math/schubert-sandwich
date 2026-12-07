import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.ShapeDirectory
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.PrimitiveDirs
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Convolution

/-! # Dense physical coefficient banks for lifted sampling constraints -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Read a coefficient of an unsigned lifted row. The first radix digit is the lift variable. -/
def samplingLiftRawGate (q radix : ℕ) (f : SamplingRowFields) (slot bit : ℕ) : AddressedGate :=
  let W := 2 ^ q
  let source := f.atom * (W * W) + (slot / radix * W + bit)
  if f.tag = 1 then
    if slot = 0 then .constant true
    else .constant (decide (slot = 1 ∧ bit = 0))
  else if f.tag = 2 then
    if f.kind = 0 then
      if slot % radix = 0 then .copy source else .constant false
    else if slot % radix = 1 then .copy source
    else if slot = 0 then .constant (decide (f.kind = 1 ∨ bit = 0))
    else .constant false
  else .constant false

/-- Feed a coefficient and zero to subtraction in the order requested by the row sign. -/
def samplingLiftOperandGate (q radix : ℕ) (f : SamplingRowFields) (slot wire : ℕ) : AddressedGate :=
  let W := 2 ^ q
  if wire < W then
    if f.lift = 0 then samplingLiftRawGate q radix f slot wire else .constant false
  else if wire < 2 * W then
    if f.lift = 0 then .constant false else samplingLiftRawGate q radix f slot (wire - W)
  else .constant false

/-- Each row coefficient is computed independently in one subtraction block. -/
abbrev samplingLiftBankCore (q n : ℕ) : LayerSchedule :=
  (wordSubtractSchedule q).replicate ((n + 1) * 2 ^ q)

/-- The bank's input route makes one indexed read of the selected row attributes. -/
def samplingLiftBankRoute (q m n d radix address wire : ℕ) : AddressedGate :=
  let block := wire / (wordSubtractSchedule q).width
  let row := block / 2 ^ q
  let f := readSamplingRowFields m (readSamplingProjectionRow m n d address row)
  samplingLiftOperandGate q radix f (block % 2 ^ q) (wire % (wordSubtractSchedule q).width)

/-- Decide whether the addressed sampling row is its first active occurrence. -/
noncomputable instance (m n d address row : ℕ) :
    Decidable (samplingProjectionRowFresh m n d address row) := by
  unfold samplingProjectionRowFresh
  infer_instance

/-- Gather the coefficient prefixes and zero absent or repeated rows. -/
noncomputable def samplingLiftBankOutput (q m n d address wire : ℕ) : AddressedGate :=
  let block := wire / 2 ^ q
  if samplingProjectionRowFresh m n d address (block / 2 ^ q) then
    .copy (block * (wordSubtractSchedule q).width + wire % 2 ^ q)
  else .constant false

/-- The output uses the same row-major prefix layout as the source coefficient bank. -/
noncomputable abbrev samplingLiftBank (source : LayerSchedule) (q m n d radix address : ℕ)
    : LayerSchedule :=
  (source.routeInto (samplingLiftBankCore q n) (samplingLiftBankRoute q m n d radix
    address)).routeInto
    (bitSource (((n + 1) * 2 ^ q) * 2 ^ q)) (samplingLiftBankOutput q m n d address)

/-- This lift bank adds one subtraction schedule and two routing layers. -/
theorem samplingLiftBank_size (source : LayerSchedule) (q m n d radix address : ℕ) :
    let bank := samplingLiftBank source q m n d radix address
    bank.literalCount = source.literalCount ∧
    bank.resultCount = ((n + 1) * 2 ^ q) * 2 ^ q ∧
    bank.depth = (source.depth + (1 + (wordSubtractSchedule q).depth)) + 1 ∧
    bank.width = max (max source.width (samplingLiftBankCore q n).width)
      (((n + 1) * 2 ^ q) * 2 ^ q) := ⟨rfl, rfl, rfl, rfl⟩

private theorem samplingLiftRawGate_directory {q radix slot bit : List Bool → ℕ}
    {f : List Bool → SamplingRowFields}
    (hq : UnaryFn q) (hr : DirectoryNat radix) (hf : SamplingRowDirectory f)
    (hs : DirectoryNat slot) (hb : DirectoryNat bit) :
    DirectoryGate (fun x => samplingLiftRawGate (q x) (radix x) (f x) (slot x) (bit x)) := by
  let W := DirectoryNat.twoPow hq
  let c := DirectoryNat.constant
  let source := (hf.atom.mul (W.mul W)).add (((hs.div hr).mul W).add hb)
  let atZero := hs.eq (c 0)
  let bitZero := hb.eq (c 0)
  let low := hs.mod hr
  let copy := DirectoryGate.copy source
  let zero := DirectoryGate.constant false
  exact .branch (hf.tag.eq (c 1))
    (.branch atZero (.constant true) (.test ((hs.eq (c 1)).and bitZero)))
    (.branch (hf.tag.eq (c 2))
      (.branch (hf.kind.eq (c 0)) (.branch (low.eq (c 0)) copy zero)
        (.branch (low.eq (c 1)) copy
          (.branch atZero (.test ((hf.kind.eq (c 1)).or bitZero)) zero))) zero)

private theorem samplingLiftOperandGate_directory {q radix slot wire : List Bool → ℕ}
    {f : List Bool → SamplingRowFields}
    (hq : UnaryFn q) (hr : DirectoryNat radix) (hf : SamplingRowDirectory f)
    (hs : DirectoryNat slot) (hi : DirectoryNat wire) :
    DirectoryGate (fun x => samplingLiftOperandGate (q x) (radix x) (f x) (slot x) (wire x)) := by
  let W := DirectoryNat.twoPow hq
  let c := DirectoryNat.constant
  let hsign := hf.lift.eq (c 0)
  let zero := DirectoryGate.constant false
  exact .branch (hi.lt W)
    (.branch hsign (samplingLiftRawGate_directory hq hr hf hs hi) zero)
    (.branch (hi.lt ((c 2).mul W))
      (.branch hsign zero (samplingLiftRawGate_directory hq hr hf hs (hi.sub W))) zero)

/-- Lift routing uses field reads and short scans of the selected row's predecessors. -/
theorem samplingLiftBank_directory {source : List Bool → LayerSchedule}
    {q m n d radix address : List Bool → ℕ} (hsource : LayerDirectory source)
    (hq : UnaryFn q) (hm : DirectoryNat m) (hn : UnaryFn n) (hd : DirectoryNat d)
    (hr : DirectoryNat radix) (ha : DirectoryNat address) :
    LayerDirectory (fun x => samplingLiftBank (source x) (q x) (m x) (n x) (d x) (radix x)
      (address x)) := by
  let W := DirectoryNat.twoPow hq
  let count := (DirectoryNat.ofUnary (hn.add (.const 1))).mul W
  let worker := PolynomialSystems.Berkowitz.wordSubtractDirectory hq
  have hin : DirectoryRouter (fun x _ wire =>
      samplingLiftBankRoute (q x) (m x) (n x) (d x) (radix x) (address x) wire) := by
    intro shape layer wire hshape _ hwire
    let width := worker.width.comp hshape
    let W' := W.comp hshape
    let block := hwire.div width
    let row := block.div W'
    let fields := DirectoryNat.readProjectionRowFields_directory (hm.comp hshape)
      (hn.comp hshape) (hd.comp hshape) (ha.comp hshape) row
    exact samplingLiftOperandGate_directory (hq.comp hshape) (hr.comp hshape) fields
      (block.mod W') (hwire.mod width)
  have hout : DirectoryRouter (fun x _ wire =>
      samplingLiftBankOutput (q x) (m x) (n x) (d x) (address x) wire) := by
    intro shape layer wire hshape _ hwire
    let W' := W.comp hshape
    let block := hwire.div W'
    let hfresh := DirectoryNat.samplingProjectionRowFresh_fpPred (hm.comp hshape)
      (hn.comp hshape) (hd.comp hshape) (ha.comp hshape) (block.div W')
    exact .branch hfresh
      (.copy ((block.mul (worker.width.comp hshape)).add (hwire.mod W')))
      (.constant false)
  exact (hsource.routeInto (worker.replicate count) hin).routeInto (LayerDirectory.source
    (count.mul W)) hout

end RelativizedClasses
