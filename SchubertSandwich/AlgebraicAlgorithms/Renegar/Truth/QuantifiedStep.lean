import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.RecoveredChart.BankResources
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Truth.BlockSchedule
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Truth.Profile
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.ExpandedStages

/-! # Compile one quantified block as a truth function of its projected signs -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Count the packed chart registers before the retained input registers. -/
abbrev qeRecoveredChartBankWidth (m n d : ℕ) : ℕ :=
  (samplingShapeOrdinal m n d).size * qeRecoveredChartPacketWidth m n d

/-- Reserve the projected sign-profile registers followed by the retained metadata. -/
abbrev qeQuantifiedTruthSource (next kept : ℕ) : LayerSchedule := bitSource (1 + 2 * next + kept)

/-- Recover the padded charts for the quantified block from the next state's sign input. -/
noncomputable abbrev qeQuantifiedTruthFrame (m next n d kept workspace clock : ℕ) : LayerSchedule :=
  qeRecoveredChartBank (qeQuantifiedTruthSource next kept) m n d 0 workspace clock

/-- Run the preceding truth schedule on a selected recovered row with the original metadata. -/
abbrev qeQuantifiedChild (previous frame : LayerSchedule) (m next n d kept row : ℕ)
    : LayerSchedule :=
  qeChildTruthWorker (bitSource frame.width) previous m n d 0
    (qeRecoveredChartBankWidth m n d + (1 + 2 * next)) row kept

/-- Every recovered row runs the preceding truth circuit on its own exact profile. -/
noncomputable def qeQuantifiedTruthStep (previous : LayerSchedule) (q m next n d kept
    chartWorkspace chartClock truthWorkspace truthClock : ℕ) (universal : Bool) : LayerSchedule :=
  let F := qeQuantifiedTruthFrame m next n d kept chartWorkspace chartClock
  let children := qeQuantifiedChild previous F m next n d kept
  let T := qeBlockTruthSchedule F q m n d (recoveryChartSlots n d) 0 truthWorkspace truthClock
    universal children
  T.routeInto (bitSource 1) AddressedGate.copy

/-- Compute the packed chart width from the chart count and packet width. -/
theorem qeRecoveredChartBankWidth_directory {m n d : List Bool → ℕ}
    (hm : DirectoryNat m) (hn : UnaryFn n) (hd : DirectoryNat d) :
    DirectoryNat (fun x => qeRecoveredChartBankWidth (m x) (n x) (d x)) := by
  let charts := DirectoryNat.samplingShapeOrdinal_size hm hn hd
  let D := DirectoryNat.sampleFactorBound_field hn hd
  let K := (DirectoryNat.constant 3).max D
  let count := (D.add (.constant 1)).add (hm.add (.constant 2))
  exact charts.mul (K.mul ((DirectoryNat.constant 1).add ((DirectoryNat.constant 2).mul count)))

/-- Compute the input frame's dimensions from the projected test count and retained length. -/
theorem qeQuantifiedTruthInput_directory {next kept : List Bool → ℕ}
    (hNext : DirectoryNat next) (hKept : DirectoryNat kept) :
    LayerDirectory (fun x => qeQuantifiedTruthSource (next x) (kept x)) :=
  LayerDirectory.source (((DirectoryNat.constant 1).add ((DirectoryNat.constant 2).mul
    hNext)).add hKept)

/-- Compute the directory of one child truth read with its chart and metadata addresses. -/
theorem qeQuantifiedChild_directory {previous frame : List Bool → LayerSchedule}
    (hPrevious : LayerDirectory previous) (hFrame : LayerDirectory frame)
    {m next n d kept row : List Bool → ℕ} (hm : DirectoryNat m) (hNext : DirectoryNat next)
    (hn : UnaryFn n) (hd : DirectoryNat d) (hKept : DirectoryNat kept) (hi : DirectoryNat row) :
    LayerDirectory (fun x => qeQuantifiedChild (previous x) (frame x) (m x) (next x) (n x) (d x)
      (kept x) (row x)) := by
  let base := (qeRecoveredChartBankWidth_directory hm hn hd).add
    ((DirectoryNat.constant 1).add ((DirectoryNat.constant 2).mul hNext))
  exact qeChildTruthWorker_directory (LayerDirectory.source hFrame.width) hPrevious hm hn hd
    (.constant 0) base hi hKept

/-- Compute the directory of the complete chart recovery and quantified truth fold. -/
theorem qeQuantifiedTruthStep_directory {previous : List Bool → LayerSchedule}
    (hPrevious : LayerDirectory previous)
    {q m next n d kept chartWorkspace chartClock truthWorkspace truthClock : List Bool → ℕ}
    (hq : UnaryFn q) (hm : DirectoryNat m) (hNext : DirectoryNat next)
    (hn : UnaryFn n) (hd : DirectoryNat d) (hKept : DirectoryNat kept)
    (hCW : DirectoryNat chartWorkspace) (hCT : DirectoryNat chartClock)
    (hTW : DirectoryNat truthWorkspace) (hTT : DirectoryNat truthClock)
    {universal : List Bool → Bool} (hUniversal : FPPred (fun x => universal x = true)) :
    LayerDirectory (fun x => qeQuantifiedTruthStep (previous x) (q x) (m x) (next x) (n x) (d x)
      (kept x) (chartWorkspace x) (chartClock x) (truthWorkspace x) (truthClock x)
        (universal x)) := by
  let frame x := qeQuantifiedTruthFrame (m x) (next x) (n x) (d x) (kept x) (chartWorkspace x)
    (chartClock x)
  let worker x := qeQuantifiedChild (previous x) (frame x) (m x) (next x) (n x) (d x) (kept x)
  have hFrame : LayerDirectory frame := qeRecoveredChartBank_directory
    (qeQuantifiedTruthInput_directory hNext hKept)
    hm hn hd (.constant 0) hCW hCT
  let slots := (DirectoryNat.constant 3).max (DirectoryNat.sampleFactorBound_field hn hd)
  have hT := qeBlockTruthSchedule_directory (worker := worker)
    hFrame hq hm hn hd slots (.constant 0) hTW hTT hUniversal
    (fun hs hi => qeQuantifiedChild_directory (hPrevious.comp hs) (hFrame.comp hs) (hm.comp hs)
      (hNext.comp hs) (hn.comp hs) (hd.comp hs) (hKept.comp hs) hi)
  exact hT.routeInto (LayerDirectory.source (.constant 1)) (fun _ _ hi => .copy hi)

/-- A quantified truth step returns a single bit. -/
theorem qeQuantifiedTruthStep_resultCount (previous : LayerSchedule)
    (q m next n d kept chartWorkspace chartClock truthWorkspace truthClock : ℕ) (universal : Bool) :
    (qeQuantifiedTruthStep previous q m next n d kept chartWorkspace chartClock truthWorkspace
      truthClock
      universal).resultCount = 1 := rfl

end RelativizedClasses
