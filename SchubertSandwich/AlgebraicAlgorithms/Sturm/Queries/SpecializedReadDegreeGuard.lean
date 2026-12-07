import SchubertSandwich.AlgebraicAlgorithms.Algebra.FirstPassingDirectory
import SchubertSandwich.AlgebraicAlgorithms.Algebra.FirstPassingExactMask
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.PackedTwoRecords
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Product.Arms
import Mathlib.Data.Fin.Rev

/-! # Degree guards from descending coefficient presence -/

namespace RelativizedClasses

open Complexity Polynomial

/-- The slot indexed by the reverse degree passes exactly at the leading nonzero coefficient. -/
theorem sturmDegreeGuardAt_spec {q : ℕ} (p : ℝ[X]) (cap : p.natDegree < 2 ^ q)
    (flags : Fin (2 ^ q) → Bool) (hFlags : ∀ i, flags i = true ↔ p.coeff i.val ≠ 0)
    (degree : Fin (2 ^ q)) :
    (firstPassingSchedule q).circuit.eval (fun i => flags i.rev) degree.rev = true ↔
      p ≠ 0 ∧ p.natDegree = degree.val := by
  by_cases hp : p = 0
  · subst p
    have h : flags degree.rev.rev = false := by
      apply Bool.eq_iff_iff.mpr
      simp [hFlags]
    rw [firstPassingSchedule_eval, h]
    simp
  let d : Fin (2 ^ q) := ⟨p.natDegree, cap⟩
  have hfirst : flags d.rev.rev = true := by
    rw [Fin.rev_rev, hFlags]
    exact leadingCoeff_ne_zero.mpr hp
  have hbefore (i : Fin (2 ^ q)) (hi : i.val < d.rev.val) : flags i.rev = false := by
    have higher : d.val < i.rev.val := Fin.lt_rev_iff.mp hi
    apply Bool.eq_iff_iff.mpr
    simp only [hFlags, coeff_eq_zero_of_natDegree_lt higher, ne_self_iff_false, Bool.false_eq_true]
  rw [firstPassingSchedule_single (fun i => flags i.rev) d.rev hfirst hbefore, decide_eq_true_eq,
    Fin.rev_inj]
  simp only [Fin.ext_iff, d]
  exact ⟨fun h => ⟨hp, h.symm⟩, fun h => h.2.symm⟩

/-- Two test banks share the low registers of the input coefficient flags. -/
def sturmDegreeGuardRoute (q wire : ℕ) : AddressedGate :=
  let S := firstPassingSchedule q
  let n := 2 ^ q
  let i := wire % S.width
  if i < n then .copy (wire / S.width * n + (n - (i + 1))) else .constant false

/-- The left and right degree guards appear in separate workspaces. -/
def sturmDegreeGuardBank (q : ℕ) : LayerSchedule :=
  (bitSource (2 * 2 ^ q)).routeInto ((firstPassingSchedule q).replicate 2) (sturmDegreeGuardRoute q)

private def sturmReversedFlags {q : ℕ} (left right : Fin (2 ^ q) → Bool)
    (row : Fin 2) (i : Fin (2 ^ q)) : Bool :=
  (if row.val = 0 then left else right) i.rev

private theorem sturmDegreeGuard_arguments {q : ℕ} (left right : Fin (2 ^ q) → Bool) :
    let S := firstPassingSchedule q
    (fun i : Fin (2 * S.width) => (sturmDegreeGuardRoute q i.val).eval
      ((bitSource (2 * 2 ^ q)).contents (carryInputs left right) 0)) =
      S.packBlocks (sturmReversedFlags left right) := by
  intro S
  funext i
  obtain ⟨r, b, he⟩ := exists_block_address i
  have hi : i = (⟨r.val * S.width + b.val, block_address_lt r b⟩ : Fin (2 * S.width)) := Fin.ext he
  have hRoute : sturmDegreeGuardRoute q (r.val * S.width + b.val) =
      if b.val < 2 ^ q then .copy (r.val * 2 ^ q + (2 ^ q - (b.val + 1))) else .constant false := by
    change (if (r.val * S.width + b.val) % S.width < 2 ^ q then
        AddressedGate.copy ((r.val * S.width + b.val) / S.width * 2 ^ q +
          (2 ^ q - ((r.val * S.width + b.val) % S.width + 1))) else AddressedGate.constant
            false) = _
    rw [block_address_div r b, block_address_mod r b]
  rw [hi]
  simp only [hRoute, LayerSchedule.packBlocks, block_address_div r b, block_address_mod r b]
  change (if b.val < 2 ^ q then AddressedGate.copy (r.val * 2 ^ q + (2 ^ q - (b.val + 1)))
    else AddressedGate.constant false).eval
      ((bitSource (2 * 2 ^ q)).contents (carryInputs left right) 0) =
    if h : b.val < 2 ^ q then sturmReversedFlags left right r ⟨b.val, h⟩ else false
  by_cases hb : b.val < 2 ^ q
  · rw [ite_eq_left hb, dite_eq_left hb, AddressedGate.eval]
    let k : Fin (2 ^ q) := ⟨b.val, hb⟩
    change _ = sturmReversedFlags left right r k
    by_cases hr : r.val = 0
    · rw [hr, Nat.zero_mul, Nat.zero_add, sturmReversedFlags, ite_eq_left hr]
      exact bitSource_carryInputs_first left right k.rev
    · have hr' : r.val = 1 := by have := r.isLt; omega
      rw [hr', Nat.one_mul, sturmReversedFlags, ite_eq_right hr]
      exact bitSource_carryInputs_second left right k.rev
  · rw [ite_eq_right hb, dite_eq_right hb, AddressedGate.eval]

/-- The bit for a given degree is the first passing bit in the descending bank. -/
theorem sturmDegreeGuardBank_read {q : ℕ} (left right : Fin (2 ^ q) → Bool)
    (row : Fin 2) (degree : Fin (2 ^ q)) :
    let S := sturmDegreeGuardBank q
    let T := firstPassingSchedule q
    S.contents (carryInputs left right) S.depth (row.val * T.width + degree.rev.val) =
      T.circuit.eval (fun i => (if row.val = 0 then left else right) i.rev) degree.rev := by
  intro S T
  unfold S sturmDegreeGuardBank
  rw [LayerSchedule.routeInto_contents, sturmDegreeGuard_arguments]
  let i := degree.rev.castLE T.resultCount_le
  exact (T.replicate_contents (sturmReversedFlags left right) T.depth row i).trans
    ((T.eval_eq_contents (sturmReversedFlags left right row) degree.rev).symm)

/-- The bank of degree guards has a polynomial-time directory from the unary address exponent. -/
theorem sturmDegreeGuardBankDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => sturmDegreeGuardBank (q x)) := by
  let n := DirectoryNat.twoPow hq
  let T := firstPassingDirectory hq
  let two := DirectoryNat.constant 2
  unfold sturmDegreeGuardBank
  apply (LayerDirectory.source (two.mul n)).routeInto (T.replicate two)
  intro shape layer wire hs _ hw
  let width := T.width.comp hs
  let N := n.comp hs
  let i := hw.mod width
  exact .branch (i.lt N) (.copy (((hw.div width).mul N).add
    (N.sub (i.add (DirectoryNat.constant 1))))) (DirectoryGate.constant false)

end RelativizedClasses
