import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.PrimitiveDirs
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks

/-! # Inner feasibility deformation on packed coefficient words -/

namespace RelativizedClasses

open Complexity

/-- Each spatial coefficient gets an independent subtractor with operands `Q` and `P`. -/
abbrev stationarityDeformationCore (q rows : ℕ) : LayerSchedule :=
  (wordSubtractSchedule q).replicate (rows * 2 ^ q)

/-- Route the moment coefficient first and the lifted coefficient second. -/
def stationarityDeformationRoute (q : ℕ) (moment : ℕ → ℕ → ℕ → AddressedGate)
    (wire : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let W := (wordSubtractSchedule q).width
  let cell := wire / W
  let bit := wire % W
  if bit < N then moment (cell / N) (cell % N) bit
  else if bit < 2 * N then .copy (cell * N + (bit - N))
  else .constant false

/-- The low radix digit selects `P` or `Q - P`. Cleared rows and higher digits are zero. -/
def stationarityDeformationOutput (q rows radix : ℕ) (active : ℕ → Bool)
    (wire : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let row := wire / N / N
  let slot := wire / N % N
  let bit := wire % N
  let cell := row * N + slot / radix
  if active row then
    if slot % radix = 0 then .copy ((stationarityDeformationCore q rows).width + (cell * N + bit))
    else if slot % radix = 1 then .copy (cell * (wordSubtractSchedule q).width + bit)
    else .constant false
  else .constant false

/-- The output has the same packed row dimensions, with the new parameter as its low digit. -/
abbrev stationarityDeformationBank (source : LayerSchedule) (q rows radix : ℕ)
    (active : ℕ → Bool) (moment : ℕ → ℕ → ℕ → AddressedGate) : LayerSchedule :=
  let core := stationarityDeformationCore q rows
  let size := (rows * 2 ^ q) * 2 ^ q
  let frame := source.routeInto (core.carryAlong size)
    (core.carryRoute (stationarityDeformationRoute q moment) AddressedGate.copy)
  frame.routeInto (bitSource size) (stationarityDeformationOutput q rows radix active)

/-- The new frame takes the input literals and adds one subtraction and two routing layers. -/
theorem stationarityDeformationBank_size (source : LayerSchedule) (q rows radix : ℕ)
    (active : ℕ → Bool) (moment : ℕ → ℕ → ℕ → AddressedGate) :
    let bank := stationarityDeformationBank source q rows radix active moment
    let size := (rows * 2 ^ q) * 2 ^ q
    bank.literalCount = source.literalCount ∧ bank.resultCount = size ∧
      bank.depth = (source.depth + (1 + (wordSubtractSchedule q).depth)) + 1 ∧
      bank.width = max (max source.width ((stationarityDeformationCore q rows).width +
        size)) size :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Uniform row activity and moment addresses give a compact directory for the packed bank. -/
theorem stationarityDeformationBank_directory {source : List Bool → LayerSchedule}
    {q rows radix : List Bool → ℕ} {active : List Bool → ℕ → Bool}
    {moment : List Bool → ℕ → ℕ → ℕ → AddressedGate}
    (hs : LayerDirectory source) (hq : UnaryFn q) (hRows : DirectoryNat rows)
    (hRadix : DirectoryNat radix)
    (hActive : ∀ {shape : List Bool → List Bool} {row : List Bool → ℕ}, shape ∈ FP →
      DirectoryNat row → FPPred (fun x => active (shape x) (row x) = true))
    (hMoment : ∀ {shape : List Bool → List Bool} {row slot bit : List Bool → ℕ}, shape ∈ FP →
      DirectoryNat row → DirectoryNat slot → DirectoryNat bit →
      DirectoryGate (fun x => moment (shape x) (row x) (slot x) (bit x))) :
    LayerDirectory (fun x => stationarityDeformationBank (source x) (q x) (rows x)
      (radix x) (active x) (moment x)) := by
  let N := DirectoryNat.twoPow hq
  let worker := PolynomialSystems.Berkowitz.wordSubtractDirectory hq
  let core := worker.replicate (hRows.mul N)
  let size := (hRows.mul N).mul N
  have hin : DirectoryRouter (fun x _ wire => stationarityDeformationRoute (q x) (moment x)
    wire) := by
    intro shape _ wire hp _ hw
    let n := N.comp hp
    let w := worker.width.comp hp
    let cell := hw.div w
    let bit := hw.mod w
    exact .branch (bit.lt n) (hMoment hp (cell.div n) (cell.mod n) bit)
      (.branch (bit.lt ((DirectoryNat.constant 2).mul n))
        (.copy ((cell.mul n).add (bit.sub n))) (.constant false))
  have hout : DirectoryRouter (fun x _ wire =>
      stationarityDeformationOutput (q x) (rows x) (radix x) (active x) wire) := by
    intro shape _ wire hp _ hw
    let n := N.comp hp
    let row := (hw.div n).div n
    let slot := (hw.div n).mod n
    let bit := hw.mod n
    let base := hRadix.comp hp
    let cell := (row.mul n).add (slot.div base)
    let tag := slot.mod base
    exact .branch (hActive hp row)
      (.branch (tag.eq (.constant 0)) (.copy ((core.width.comp hp).add ((cell.mul n).add bit)))
        (.branch (tag.eq (.constant 1))
          (.copy ((cell.mul (worker.width.comp hp)).add bit)) (.constant false))) (.constant false)
  exact (hs.routeCarryAlong core size hin (fun _ _ hw => .copy hw)).routeInto
    (LayerDirectory.source size) hout

end RelativizedClasses
