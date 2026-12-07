import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ScheduleFamilyInputAt
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Product.Arms

/-! # Broadcast one input into independent arms with common dimensions -/

namespace RelativizedClasses

open Complexity

/-- Copy one common input prefix into a padded schedule family's every block. -/
def broadcastFamilyRoute (width literals wire : ℕ) : AddressedGate :=
  if wire % width < literals then .copy (wire % width) else .constant false

/-- Every arm sees the same literals, with zero filling all unused local wires. -/
abbrev broadcastFamily (family : ℕ → LayerSchedule) (blocks : ℕ) : LayerSchedule :=
  let S := family 0
  (bitSource S.literalCount).routeInto (parallelScheduleFamily family blocks S.width S.depth)
    (broadcastFamilyRoute S.width S.literalCount)

private theorem broadcastFamily_pack {family : ℕ → LayerSchedule} {blocks : ℕ}
    (hL : ∀ j : Fin blocks, (family j.val).literalCount = (family 0).literalCount)
    (hW : ∀ j : Fin blocks, (family j.val).width = (family 0).width)
    (hD : ∀ j : Fin blocks, (family j.val).depth = (family 0).depth)
    (input : Fin (family 0).literalCount → Bool) :
    let S := family 0
    let args := fun j : Fin blocks => input ∘ Fin.cast (hL j)
    (fun i : Fin (blocks * S.width) =>
      (broadcastFamilyRoute S.width S.literalCount i.val).eval ((bitSource S.literalCount).contents
        input 0)) =
      parallelScheduleInputs (width := S.width) args := by
  intro S args
  funext i
  obtain ⟨b, k, he⟩ := exists_block_address i
  have hi : i = ⟨b.val * S.width + k.val, block_address_lt b k⟩ := Fin.ext he
  conv_rhs => rw [hi, parallelScheduleInputs_at hW hD]
  change (if i.val % S.width < S.literalCount then AddressedGate.copy (i.val % S.width)
    else .constant false).eval ((bitSource S.literalCount).contents input 0) = _
  rw [show i.val = b.val * S.width + k.val from he, block_address_mod b k]
  by_cases h : k.val < S.literalCount
  · have hb : k.val < (family b.val).literalCount := (hL b).symm ▸ h
    rw [ite_eq_left h, AddressedGate.eval, bitSource_contents input ⟨k.val, h⟩,
      LayerSchedule.contents,
      dite_eq_left hb]
    rfl
  · have hb : ¬ k.val < (family b.val).literalCount := (hL b).symm ▸ h
    rw [ite_eq_right h, AddressedGate.eval, LayerSchedule.contents, dite_eq_right hb]

/-- The indicated block contains its own computation on the common input. -/
theorem broadcastFamily_contents {family : ℕ → LayerSchedule} {blocks : ℕ}
    (hL : ∀ j : Fin blocks, (family j.val).literalCount = (family 0).literalCount)
    (hW : ∀ j : Fin blocks, (family j.val).width = (family 0).width)
    (hD : ∀ j : Fin blocks, (family j.val).depth = (family 0).depth)
    (input : Fin (family 0).literalCount → Bool) (b : Fin blocks) (k : Fin (family 0).width) :
    (broadcastFamily family blocks).contents input (broadcastFamily family blocks).depth
      (b.val * (family 0).width + k.val) =
      (family b.val).contents (input ∘ Fin.cast (hL b)) (family 0).depth k.val := by
  rw [LayerSchedule.routeInto_contents, broadcastFamily_pack hL hW hD input]
  exact parallelScheduleFamily_contents hW hD (fun j => input ∘ Fin.cast (hL j)) _ b k

/-- The broadcast layer and all addressed arms share a compact directory. -/
theorem broadcastFamilyDirectory {family : List Bool → ℕ → LayerSchedule}
    {blocks : List Bool → ℕ} (hb : DirectoryNat blocks)
    (h0 : LayerDirectory (fun x => family x 0))
    (gate : ∀ {shape : List Bool → List Bool} {block layer wire : List Bool → ℕ},
      shape ∈ FP → DirectoryNat block → DirectoryNat layer → DirectoryNat wire →
      DirectoryGate (fun x => (family (shape x) (block x)).gate (layer x) (wire x))) :
    LayerDirectory (fun x => broadcastFamily (family x) (blocks x)) := by
  apply (LayerDirectory.source h0.literalCount).routeInto
    (parallelScheduleFamilyDirectory (family := family) hb h0.width h0.depth gate)
  intro shape layer wire hs _ hw
  let bit := hw.mod (h0.width.comp hs)
  exact .branch (bit.lt (h0.literalCount.comp hs)) (.copy bit) (DirectoryGate.constant false)

end RelativizedClasses
