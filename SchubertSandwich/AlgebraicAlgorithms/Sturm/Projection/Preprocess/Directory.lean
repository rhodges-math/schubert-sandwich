import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Preprocess.Flags
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Preprocess.AddressDirectory

/-! # Directory and resource bounds for the parallel preprocessing flags -/

namespace RelativizedClasses

open Complexity

/-- The gate that detects a preprocessing check mismatch is polynomial-time addressable. -/
theorem sturmPreprocessCheckDirectory {e base columnStart key check j : List Bool → ℕ}
    (he : UnaryFn e) (hb : DirectoryNat base) (hc : DirectoryNat columnStart)
    (hk : DirectoryNat key) (ht : DirectoryNat check) (hj : DirectoryNat j) :
    DirectoryGate (fun x => sturmPreprocessCheckMismatch (e x) (base x) (columnStart x)
      (key x) (check x) (j x)) := by
  let c := DirectoryNat.constant
  let first := ht.eq (c 2)
  let common := ht.eq (c 5)
  let d := sturmPreprocessDegreeDirectory he hk ht
  let limit := sturmPreprocessDegreeDirectory he hk (DirectoryNat.branch first (c 0) (c 3))
  let column := hc.add (sturmPreprocessSiteAddressDirectory he hk ht hj)
  let address := hb.add (((c 1).add ((c 2).mul column)).add (c 1))
  let copy := DirectoryGate.copy address
  let neg := DirectoryGate.neg address
  let pass := DirectoryGate.constant false
  let fail := DirectoryGate.constant true
  have hFirst := DirectoryGate.branch (limit.lt d) fail
    (DirectoryGate.branch (hj.eq d) copy (DirectoryGate.branch (hj.lt d) neg pass))
  have hHigh := DirectoryGate.branch (sturmPreprocessZeroDirectory hk ht)
    (DirectoryGate.branch (d.eq (c 0)) neg fail)
    (DirectoryGate.branch (hj.eq d) copy (DirectoryGate.branch (d.lt hj) neg pass))
  exact .branch (first.or common) hFirst hHigh

/-- The bank of preprocessing acceptance flags has a polynomial-time schedule directory. -/
theorem sturmPreprocessFlagsDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {e base columnStart : List Bool → ℕ} (he : UnaryFn e) (hb : DirectoryNat base)
    (hc : DirectoryNat columnStart) :
    LayerDirectory (fun x => sturmPreprocessFlags (S x) (e x) (base x) (columnStart x)) := by
  let keyExponent := (he.mul (.const 8)).add (.const 3)
  let count := DirectoryNat.twoPow keyExponent
  let guardExponent := (UnaryFn.const 3).add he
  let block := DirectoryNat.twoPow guardExponent
  let cap := DirectoryNat.twoPow he
  have hMismatch : LayerDirectory (fun x =>
      sturmPreprocessMismatchBank (S x) (e x) (base x) (columnStart x)) := by
    apply hS.routeInto ((balancedDisjunctionDirectory guardExponent).replicate count)
    intro shape layer wire hf _ hw
    let slot := hw.mod (block.comp hf)
    let size := cap.comp hf
    exact sturmPreprocessCheckDirectory (he.comp hf) (hb.comp hf) (hc.comp hf)
      (hw.div (block.comp hf)) (slot.div size) (slot.mod size)
  exact hMismatch.routeInto (LayerDirectory.source count) fun hf _ hw => .neg (hw.mul
    (block.comp hf))

/-- The preprocessing flag bank adds exactly the address exponent plus five layers. -/
theorem sturmPreprocessFlags_depth (S : LayerSchedule) (e base columnStart : ℕ) :
    (sturmPreprocessFlags S e base columnStart).depth = S.depth + e + 5 := by
  change S.depth + (1 + (3 + e)) + (1 + 0) = _
  omega

/-- The flag bank width is the maximum of the source width and the parallel key-by-check
workspace. -/
theorem sturmPreprocessFlags_width (S : LayerSchedule) (e base columnStart : ℕ) :
    (sturmPreprocessFlags S e base columnStart).width =
      max S.width (2 ^ sturmPreprocessKeyExponent e * 2 ^ (3 + e)) := by
  let count := 2 ^ sturmPreprocessKeyExponent e
  let width := 2 ^ (3 + e)
  change max (max S.width (count * width)) count = _
  exact max_eq_left ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans (le_max_right _ _))

end RelativizedClasses
