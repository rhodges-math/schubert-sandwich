import SchubertSandwich.CompactIncidence.BottSamelsonImage
import SchubertSandwich.CompactIncidence.DiskCells
import SchubertSandwich.CompactIncidence.DiskSubwords
import SchubertSandwich.FlagVarieties.TypeA.Permutations.ReducedSubwords
import Mathlib.Topology.ClusterPt

/-!
# Disk-word images and closed Schubert varieties

Nonzero disk parameters give the open cell. They are dense in all complex
word parameters, so continuity and analytic closedness put every disk word
in its Schubert variety. Bruhat lifting and zero insertion cover every cell
below the canonical word, hence every point of its Schubert variety.
-/

noncomputable section

namespace CompactIncidence

open FlagVarieties Schubert Schubert.FinPermutation SchubertIntersections
open scoped Classical Matrix.Norms.Frobenius

/-- The disk-word flag varies continuously in all complex word parameters. -/
theorem continuous_diskWordFlag {n m : ℕ} (a : Fin m → Fin (n - 1)) :
    Continuous (diskWordFlag a) := by
  let f : (Fin m → ℂ) → Matrix.unitaryGroup (Fin n) ℂ :=
    fun z => ⟨diskWord a z, diskWord_mem_unitaryGroup a z⟩
  have hf : Continuous f := (contDiff_diskWord 0 a).continuous.subtype_mk _
  have hflag := (continuous_matrixFlag_unitary n).comp hf
  apply hflag.congr
  intro z
  dsimp only [Function.comp_apply]
  exact matrixFlag_congr' (hg := Matrix.UnitaryGroup.det_isUnit (f z)) rfl

/-- Every reduced disk-word flag lies in its Schubert variety, including
zero strata. -/
theorem diskWordFlag_mem_schubertSet {n m : ℕ} (a : Fin m → Fin (n - 1))
    (hred : (applyRightAdjacentWord
      (List.ofFn (fun i => adjacentPositionOfIndex (a i))) (Equiv.refl (Fin n))).length = m)
    (z : Fin m → ℂ) :
    diskWordFlag a z ∈ schubertSet (applyRightAdjacentWord
      (List.ofFn (fun i => adjacentPositionOfIndex (a i))) (Equiv.refl (Fin n))) := by
  let w := applyRightAdjacentWord
    (List.ofFn (fun i => adjacentPositionOfIndex (a i))) (Equiv.refl (Fin n))
  let S : Set (Fin m → ℂ) := {z | ∀ i, z i ≠ 0}
  have hdense : Dense S := by
    convert dense_pi Set.univ (fun (_ : Fin m) _ => dense_compl_singleton (0 : ℂ)) using 1
    ext x
    simp only [S, Set.mem_pi, Set.mem_univ, Set.mem_compl_iff,
      Set.mem_singleton_iff, forall_const, Set.mem_ofPred_eq]
  have hsub : S ⊆ (diskWordFlag a) ⁻¹' schubertSet w := by
    intro y hy
    let q : Fin m → ℂˣ := fun i => Units.mk0 (y i) (hy i)
    change diskWordFlag a (fun i => (q i).val) ∈ schubertSet w
    rw [diskWordFlag_eq_affineFlag,
      simpleBruhatWordFlag_eq_cellFlag (fun i => adjacentPositionOfIndex (a i)) hred]
    exact cellFlag_mem_schubertSet w _
  have hclosed : IsClosed ((diskWordFlag a) ⁻¹' schubertSet w) :=
    (isClosed_schubertSet w).preimage (continuous_diskWordFlag a)
  exact closure_minimal hsub hclosed (hdense z)

/-- The prescribed canonical disk word lies in its closed Schubert variety. -/
theorem canonical_diskWordFlag_mem_schubertSet {n : ℕ} (w : Equiv.Perm (Fin n))
    (z : Fin (canonicalReducedWord w).length → ℂ) :
    diskWordFlag (canonicalReducedWord w).get z ∈ schubertSet w := by
  have hword : List.ofFn (fun i : Fin (canonicalReducedWord w).length =>
      adjacentPositionOfIndex ((canonicalReducedWord w).get i)) =
      (canonicalReducedWord w).map adjacentPositionOfIndex := by
    change List.ofFn (adjacentPositionOfIndex ∘ (canonicalReducedWord w).get) = _
    rw [← List.map_ofFn, List.ofFn_get]
  have hperm : applyRightAdjacentWord (List.ofFn (fun i =>
      adjacentPositionOfIndex ((canonicalReducedWord w).get i))) (Equiv.refl (Fin n)) = w := by
    rw [hword, canonicalReducedWord_product]
  have hred : (applyRightAdjacentWord (List.ofFn (fun i =>
      adjacentPositionOfIndex ((canonicalReducedWord w).get i)))
        (Equiv.refl (Fin n))).length = (canonicalReducedWord w).length := by
    rw [hperm, canonicalReducedWord_length]
  simpa only [hperm] using diskWordFlag_mem_schubertSet (canonicalReducedWord w).get hred z
/-- Every point of the Schubert variety is represented by any
prescribed reduced disk word. -/
theorem exists_closed_diskWordFlag {n : ℕ}
    (A : List (Fin (n - 1)))
    (hred : (applyRightAdjacentWord (A.map adjacentPositionOfIndex)
      (Equiv.refl (Fin n))).length = A.length)
    {P : CoordinateFlag ℂ n} (hP : P ∈ schubertSet
      (applyRightAdjacentWord (A.map adjacentPositionOfIndex) (Equiv.refl (Fin n)))) :
    ∃ z : Fin A.length → ℂ, (∀ i, ‖z i‖ ≤ 1) ∧ diskWordFlag A.get z = P := by
  obtain ⟨v, x, hvw, hx⟩ := exists_cellFlag_eq_of_mem_schubertSet _ hP
  obtain ⟨L, hsub, hperm, hlength⟩ := exists_reduced_label_subword A hred hvw
  have hword : List.ofFn (fun i : Fin L.length => adjacentPositionOfIndex (L.get i)) =
      L.map adjacentPositionOfIndex := by
    change List.ofFn (adjacentPositionOfIndex ∘ L.get) = _
    rw [← List.map_ofFn, List.ofFn_get]
  have hwordperm : applyRightAdjacentWord
      (List.ofFn (fun i : Fin L.length => adjacentPositionOfIndex (L.get i)))
        (Equiv.refl (Fin n)) = v := by
    rw [hword, hperm]
  have hredL : (applyRightAdjacentWord
      (List.ofFn (fun i : Fin L.length => adjacentPositionOfIndex (L.get i)))
        (Equiv.refl (Fin n))).length = L.length := by
    rw [hwordperm]
    exact hlength.symm
  have hcover := exists_closed_diskWordFlag_eq_cellFlag L.get hredL
  rw [hwordperm] at hcover
  obtain ⟨p, hp, hflag⟩ := hcover x
  obtain ⟨z, hz, hframe⟩ := exists_diskWordUnit_extension hsub (fun i => (p i).val) hp
  have hflags : diskWordFlag A.get z = diskWordFlag L.get (fun i => (p i).val) :=
    congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) ℂ =>
      matrixFlag g.val ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)) hframe
  exact ⟨z, hz, hflags.trans (hflag.trans hx)⟩

/-- Every Schubert point is represented by its canonical word on closed disks. -/
theorem exists_canonical_closed_diskWordFlag {n : ℕ} (w : Equiv.Perm (Fin n))
    {P : CoordinateFlag ℂ n} (hP : P ∈ schubertSet w) :
    ∃ z : Fin (canonicalReducedWord w).length → ℂ, (∀ i, ‖z i‖ ≤ 1) ∧
      diskWordFlag (canonicalReducedWord w).get z = P := by
  have hred : (applyRightAdjacentWord
      ((canonicalReducedWord w).map adjacentPositionOfIndex) (Equiv.refl (Fin n))).length =
        (canonicalReducedWord w).length := by
    rw [canonicalReducedWord_product, canonicalReducedWord_length]
  have hcover := exists_closed_diskWordFlag (canonicalReducedWord w) hred
    (P := P)
  rw [canonicalReducedWord_product] at hcover
  exact hcover hP

/-- The successive-replacement construction for a reduced word gives its Schubert variety. -/
theorem bottSamelsonImage_eq_schubertSet {n : ℕ}
    (A : List (Fin (n - 1)))
    (hred : (applyRightAdjacentWord (A.map adjacentPositionOfIndex)
      (Equiv.refl (Fin n))).length = A.length) :
    bottSamelsonImage A = schubertSet (applyRightAdjacentWord (A.map adjacentPositionOfIndex)
      (Equiv.refl (Fin n))) := by
  rw [← diskWordFlag_closedImage_bott A]
  ext P
  constructor
  · rintro ⟨z, _, rfl⟩
    have hword : List.ofFn (fun i : Fin A.length => adjacentPositionOfIndex (A.get i)) =
        A.map adjacentPositionOfIndex := by
      change List.ofFn (adjacentPositionOfIndex ∘ A.get) = _
      rw [← List.map_ofFn, List.ofFn_get]
    have hredA : (applyRightAdjacentWord
        (List.ofFn (fun i : Fin A.length => adjacentPositionOfIndex (A.get i)))
          (Equiv.refl (Fin n))).length = A.length := by
      rwa [hword]
    simpa only [hword] using diskWordFlag_mem_schubertSet A.get hredA z
  · intro hP
    obtain ⟨z, hz, hflag⟩ := exists_closed_diskWordFlag A hred hP
    exact ⟨z, hz, hflag⟩

/-- The closed disk image of every reduced word is exactly its Schubert variety. -/
theorem diskWordFlag_closedImage_eq_schubertSet {n : ℕ}
    (A : List (Fin (n - 1)))
    (hred : (applyRightAdjacentWord (A.map adjacentPositionOfIndex)
      (Equiv.refl (Fin n))).length = A.length) :
    diskWordFlag A.get '' {z : Fin A.length → ℂ | ∀ i, ‖z i‖ ≤ 1} =
      schubertSet (applyRightAdjacentWord (A.map adjacentPositionOfIndex)
        (Equiv.refl (Fin n))) := by
  exact (diskWordFlag_closedImage_bott A).trans (bottSamelsonImage_eq_schubertSet A hred)

end CompactIncidence
