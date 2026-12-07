import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Readout.SpecializedReadSelect
import Mathlib.Data.Fin.Rev

/-! # Presence and parity bits from the descending rank mask -/

namespace RelativizedClasses

open Complexity

/-- Every passing column contributes presence, and odd degrees contribute parity. -/
def sturmPivotMetadataAddress (q base dead wire : ℕ) : ℕ :=
  let n := 2 ^ q
  let i := wire / n
  let j := wire % n
  if i % 2 = 0 ∨ (n - (j + 1)) % 2 = 1 then base + (i / 2 * n + j) else dead

/-- Gather the presence and parity of each selected degree. -/
def sturmPivotMetadata (S : LayerSchedule) (q base : ℕ) : LayerSchedule :=
  let address := sturmPivotMetadataAddress q base S.width
  sturmSelectionSchedule S q (2 ^ q * 2) address address address address

private theorem sturmPivotMetadata_read {S : LayerSchedule} {q base : ℕ}
    (input : Fin S.literalCount → Bool) (rank : Fin (2 ^ q)) (bit : Fin 2) :
    let read := S.contents input S.depth
    (sturmPivotMetadata S q base).circuit.eval input
      ⟨rank.val * 2 + bit.val, block_address_lt rank bit⟩ =
      decide (∃ j : Fin (2 ^ q), (bit.val = 0 ∨ j.rev.val % 2 = 1) ∧
        read (base + (rank.val * 2 ^ q + j.val)) = true) := by
  intro read
  let out : Fin (2 ^ q * 2) := ⟨rank.val * 2 + bit.val, block_address_lt rank bit⟩
  let addr := sturmPivotMetadataAddress q base S.width
  unfold sturmPivotMetadata
  refine (sturmSelectionSchedule_eval addr addr addr addr input out).trans ?_
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, and_self]
  apply exists_congr
  intro j
  change read (addr (out.val * 2 ^ q + j.val)) = true ↔ _
  have hAddr : addr (out.val * 2 ^ q + j.val) =
      if bit.val = 0 ∨ j.rev.val % 2 = 1 then base + (rank.val * 2 ^ q + j.val) else S.width := by
    unfold addr sturmPivotMetadataAddress
    dsimp only
    rw [block_address_div out j, block_address_mod out j,
      show out.val / 2 = rank.val from block_address_div rank bit,
      show out.val % 2 = bit.val from block_address_mod rank bit]
    rfl
  rw [hAddr]
  by_cases h : bit.val = 0 ∨ j.rev.val % 2 = 1
  · simp only [h, ite_true, true_and]
  · rw [ite_eq_right h]
    change S.contents input S.depth S.width = true ↔ _
    rw [contents_zero_outside S input S.depth S.width (Nat.lt_irrefl _)]
    simp only [h, Bool.false_eq_true, false_and]

/-- For an active selected pivot, the metadata bits mark presence and encode the parity of its
reversed index. -/
theorem sturmPivotMetadata_active {S : LayerSchedule} {q base : ℕ}
    (input : Fin S.literalCount → Bool) (rank selected : Fin (2 ^ q)) (b : Fin 2)
    (hRank : ∀ j : Fin (2 ^ q), S.contents input S.depth (base + (rank.val * 2 ^ q + j.val)) =
      decide (j = selected)) :
    (sturmPivotMetadata S q base).circuit.eval input ⟨rank.val * 2 + b.val, block_address_lt
      rank b⟩ =
      decide (b.val = 0 ∨ selected.rev.val % 2 = 1) := by
  rw [sturmPivotMetadata_read]
  apply Bool.eq_iff_iff.mpr
  simp only [hRank, decide_eq_true_eq]
  exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨selected, h, rfl⟩⟩

/-- When a rank row is entirely false, both corresponding metadata bits are false. -/
theorem sturmPivotMetadata_padding {S : LayerSchedule} {q base : ℕ}
    (input : Fin S.literalCount → Bool) (rank : Fin (2 ^ q)) (b : Fin 2)
    (hRank : ∀ j : Fin (2 ^ q), S.contents input S.depth (base + (rank.val * 2 ^ q + j.val))
      = false) :
    (sturmPivotMetadata S q base).circuit.eval input ⟨rank.val * 2 + b.val, block_address_lt rank b⟩
      = false := by
  rw [sturmPivotMetadata_read]
  apply decide_eq_false
  rintro ⟨j, _, h⟩
  rw [hRank j] at h
  exact Bool.false_ne_true h

/-- The schedule that reads active flags and degree parity from pivot ranks has a polynomial-time
directory. -/
theorem sturmPivotMetadataDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q base : List Bool → ℕ} (hq : UnaryFn q) (hb : DirectoryNat base) :
    LayerDirectory (fun x => sturmPivotMetadata (S x) (q x) (base x)) := by
  let n := DirectoryNat.twoPow hq
  let two := DirectoryNat.constant 2
  let one := DirectoryNat.constant 1
  have hA : SturmBitAddress (fun x => sturmPivotMetadataAddress (q x) (base x) (S x).width) := by
    intro shape wire hs hw
    let N := n.comp hs
    let i := hw.div N
    let j := hw.mod N
    let d := N.sub (j.add one)
    exact DirectoryNat.branch (((i.mod two).eq (DirectoryNat.constant 0)).or ((d.mod two).eq one))
      ((hb.comp hs).add (((i.div two).mul N).add j)) (hS.width.comp hs)
  exact sturmSelectionScheduleDirectory hS hq (n.mul two) hA hA hA hA

end RelativizedClasses
