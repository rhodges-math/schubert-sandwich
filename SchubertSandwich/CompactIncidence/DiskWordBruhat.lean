import SchubertSandwich.CompactIncidence.BruhatFactorization
import SchubertSandwich.CompactIncidence.DiskWord
import SchubertSandwich.RationalRotations.Bruhat
import SchubertSandwich.SchubertIntersections.BorelWord

/-! # Disk-word absorption

Nonzero disk parameters factor each rotation into its signed representative
and upper residual. Successive absorption is injective on the open disks and
covers all affine parameters when their boundary circles are included.
-/

noncomputable section

namespace CompactIncidence

open Schubert.FinPermutation SchubertIntersections RationalRotations
open scoped Classical

/-- The upper residual after absorbing one nonzero disk rotation. -/
def diskWordNextUpper {n : ℕ} (a : Fin (n - 1)) (b : UpperUnits n ℂ) (z : ℂˣ) :
    UpperUnits n ℂ :=
  let r := borelAbsorption (adjacentPositionOfIndex a) b (bruhatParameter z.val)
  let s := diskBruhatResidual a z.val z.ne_zero
  ⟨r.val * s.val, by
    change (r.val.val * s.val.val).IsUpperTriangular
    exact r.property.mul s.property⟩

/-- One absorbed disk step preserves the invertible frame product. -/
theorem diskWordNextUpper_identity {n : ℕ} (a : Fin (n - 1))
    (b : UpperUnits n ℂ) (z : ℂˣ) :
    b.val * diskRotationUnit a z.val =
      simpleBruhatUnit (adjacentPositionOfIndex a)
        (borelBruhatParameter (adjacentPositionOfIndex a) b (bruhatParameter z.val)) *
          (diskWordNextUpper a b z).val := by
  rw [diskRotationUnit_factor a z.ne_zero, ← mul_assoc, borelAbsorption_identity, mul_assoc]
  rfl

/-- The affine parameters and final upper factor of a nonzero disk word. -/
def diskWordBruhatData : {n m : ℕ} → (Fin m → Fin (n - 1)) → UpperUnits n ℂ →
    (Fin m → ℂˣ) → (Fin m → ℂ) × UpperUnits n ℂ
  | _, 0, _, b, _ => (Fin.elim0, b)
  | _, m + 1, a, b, z =>
    let D := diskWordBruhatData (fun i : Fin m => a i.succ)
      (diskWordNextUpper (a 0) b (z 0)) (fun i => z i.succ)
    (Fin.cons (borelBruhatParameter (adjacentPositionOfIndex (a 0)) b
      (bruhatParameter (z 0).val)) D.1, D.2)

/-- Repeated disk absorption preserves the complete ordered matrix-frame product. -/
theorem diskWordBruhatData_identity {n m : ℕ} (a : Fin m → Fin (n - 1))
    (b : UpperUnits n ℂ) (z : Fin m → ℂˣ) :
    b.val * diskWordUnit a (fun i => (z i).val) =
      simpleBruhatWord (fun i => adjacentPositionOfIndex (a i))
        (diskWordBruhatData a b z).1 * (diskWordBruhatData a b z).2.val := by
  induction m generalizing b with
  | zero => simp only [diskWordUnit_nil, simpleBruhatWord_nil, diskWordBruhatData,
      mul_one, one_mul]
  | succ m ih =>
    rw [diskWordUnit_succ]
    change b.val * (diskRotationUnit (a 0) (z 0).val *
      diskWordUnit (fun i : Fin m => a i.succ) (fun i => (z i.succ).val)) = _
    simp only [diskWordBruhatData, simpleBruhatWord_succ, Fin.cons_zero, Fin.cons_succ]
    rw [← mul_assoc, diskWordNextUpper_identity, mul_assoc,
      ih (fun i => a i.succ) (diskWordNextUpper (a 0) b (z 0)) (fun i => z i.succ),
      ← mul_assoc]

/-- Closed nonzero disks cover every affine signed-word parameter family. -/
theorem diskWordBruhatData_surjective {n m : ℕ} (a : Fin m → Fin (n - 1))
    (b : UpperUnits n ℂ) (q : Fin m → ℂ) :
    ∃ z : Fin m → ℂˣ, (∀ i, ‖(z i).val‖ ≤ 1) ∧ (diskWordBruhatData a b z).1 = q := by
  induction m generalizing b with
  | zero =>
    refine ⟨Fin.elim0, (fun i => Fin.elim0 i), ?_⟩
    exact Subsingleton.elim _ _
  | succ m ih =>
    obtain ⟨t₀, ht₀⟩ :=
      (borelBruhatParameter_bijective (adjacentPositionOfIndex (a 0)) b).2 (q 0)
    obtain ⟨ζ, hζ, hbound, hparameter⟩ := exists_bruhatDisk t₀
    let z₀ : ℂˣ := Units.mk0 ζ hζ
    obtain ⟨tail, htailbound, htail⟩ := ih (fun i => a i.succ)
      (diskWordNextUpper (a 0) b z₀) (fun i => q i.succ)
    refine ⟨Fin.cons z₀ tail, ?_, ?_⟩
    · intro i
      exact Fin.cases hbound htailbound i
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · change borelBruhatParameter (adjacentPositionOfIndex (a 0)) b
          (bruhatParameter ζ) = q 0
        rw [hparameter]
        exact ht₀
      · exact congrFun htail j

end CompactIncidence
