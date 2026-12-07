import SchubertSandwich.CompactIncidence.BottSamelsonRotations
import SchubertSandwich.CompactIncidence.DiskWord

/-! # Disk coordinates on successive flag replacements

Transport reduces each replacement to a line between two consecutive standard subspaces.
Appending its closed-disk coordinate realizes exactly the next Bott–Samelson image.
-/

noncomputable section

namespace CompactIncidence

open FlagVarieties FlagVarieties.Foundations SchubertIntersections

/-- Every one-step replacement after an invertible frame is realized by a closed disk. -/
theorem exists_diskRotation_step {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (a : Fin (n - 1)) (G : CoordinateFlag ℂ n)
    (hG : FlagStepRelated a
      (matrixFlag g.val ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)) G) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧
      matrixFlag (g * diskRotationUnit a z).val
        ((Matrix.isUnit_iff_isUnit_det _).mp (g * diskRotationUnit a z).isUnit) = G := by
  have hbase : flagTransport n (g, FlagScheme.standardRingFlag n ℂ) =
      matrixFlag g.val ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit) := by
    rw [standardRingFlag_eq_matrixFlag]
    simpa only [flagTransport, Units.val_one, mul_one] using
      matrixFlag_units_transport g 1
  have htr := hG.transport g⁻¹
  rw [← hbase, flagTransport_inv_mul] at htr
  obtain ⟨z, hz, hflag⟩ := exists_diskRotation_standard_step a
    (flagTransport n (g⁻¹, G)) htr
  refine ⟨z, hz, ?_⟩
  have hh := congrArg (fun Q => flagTransport n (g, Q)) hflag
  rw [flagTransport_mul_inv] at hh
  exact (matrixFlag_units_transport g (diskRotationUnit a z)).symm.trans hh

/-- A word of disk rotations performs its chronological list of middle-step replacements. -/
theorem diskWordFlag_mem_bottImage {n m : ℕ} (a : Fin m → Fin (n - 1))
    (z : Fin m → ℂ) : diskWordFlag a z ∈ bottSamelsonImage (List.ofFn a) := by
  induction m with
  | zero =>
    simp only [List.ofFn_zero, bottSamelsonImage_nil, Set.mem_singleton_iff]
    exact (matrixFlag_congr' (diskWord_nil a z)).trans
      standardRingFlag_eq_matrixFlag.symm
  | succ m ih =>
    rw [List.ofFn_succ', List.concat_eq_append, mem_bottSamelsonImage_snoc]
    let b : Fin m → Fin (n - 1) := fun i => a i.castSucc
    let y : Fin m → ℂ := fun i => z i.castSucc
    refine ⟨diskWordFlag b y, ih b y, ?_⟩
    have hframe : diskWordUnit a z =
        diskWordUnit b y * diskRotationUnit (a (Fin.last m)) (z (Fin.last m)) := by
      apply Units.ext
      exact diskWord_snoc a z
    have hflags : diskWordFlag a z = matrixFlag
        (diskWordUnit b y * diskRotationUnit (a (Fin.last m)) (z (Fin.last m))).val
        ((Matrix.isUnit_iff_isUnit_det _).mp
          (diskWordUnit b y * diskRotationUnit (a (Fin.last m)) (z (Fin.last m))).isUnit) :=
      matrixFlag_congr' (congrArg Units.val hframe)
    intro j hj
    exact (congrArg (fun F : CoordinateFlag ℂ n => (F.step j).toSubmodule) hflags).trans
      (diskRotationFlag_step (diskWordUnit b y) (a (Fin.last m)) (z (Fin.last m)) j hj)

/-- Every flag in an iterated replacement image has bounded disk coordinates. -/
theorem exists_diskWord_of_bottImage {n m : ℕ} (a : Fin m → Fin (n - 1))
    (G : CoordinateFlag ℂ n) (hG : G ∈ bottSamelsonImage (List.ofFn a)) :
    ∃ z : Fin m → ℂ, (∀ i, ‖z i‖ ≤ 1) ∧ diskWordFlag a z = G := by
  induction m generalizing G with
  | zero =>
    have hstd : G = FlagScheme.standardRingFlag n ℂ := by
      simpa only [List.ofFn_zero, bottSamelsonImage_nil, Set.mem_singleton_iff] using hG
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    exact (matrixFlag_congr' (diskWord_nil a Fin.elim0)).trans
      (standardRingFlag_eq_matrixFlag.symm.trans hstd.symm)
  | succ m ih =>
    rw [List.ofFn_succ', List.concat_eq_append, mem_bottSamelsonImage_snoc] at hG
    obtain ⟨F, hF, hstep⟩ := hG
    let b : Fin m → Fin (n - 1) := fun i => a i.castSucc
    obtain ⟨y, hy, hflag⟩ := ih b F hF
    rw [← hflag] at hstep
    obtain ⟨t, ht, hlast⟩ := exists_diskRotation_step (diskWordUnit b y)
      (a (Fin.last m)) G hstep
    let z : Fin (m + 1) → ℂ := Fin.lastCases t y
    have hz (i : Fin (m + 1)) : ‖z i‖ ≤ 1 := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [z, Fin.lastCases_last] using ht
      · simpa only [z, Fin.lastCases_castSucc] using hy j
    refine ⟨z, hz, ?_⟩
    have hframe : diskWordUnit a z = diskWordUnit b y *
        diskRotationUnit (a (Fin.last m)) t := by
      apply Units.ext
      simpa only [coe_diskWordUnit, Units.val_mul, coe_diskRotationUnit,
        Fin.lastCases_castSucc, Fin.lastCases_last, z, b] using diskWord_snoc a z
    exact (matrixFlag_congr' (congrArg Units.val hframe)).trans hlast

/-- Closed disk coordinates give exactly the intrinsic Bott–Samelson flag image. -/
theorem diskWordFlag_closedImage_bott {n : ℕ} (A : List (Fin (n - 1))) :
    diskWordFlag A.get '' {z : Fin A.length → ℂ | ∀ i, ‖z i‖ ≤ 1} =
      bottSamelsonImage A := by
  ext G
  constructor
  · rintro ⟨z, _, rfl⟩
    simpa only [List.ofFn_get] using diskWordFlag_mem_bottImage A.get z
  · intro hG
    obtain ⟨z, hz, hflag⟩ := exists_diskWord_of_bottImage A.get G
      (by simpa only [List.ofFn_get] using hG)
    exact ⟨z, hz, hflag⟩

end CompactIncidence
