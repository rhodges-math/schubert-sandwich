import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Product.Arms

/-! # Route dense prefixes between independently padded banks -/

namespace RelativizedClasses

open Complexity

/-- Feed each target block with the leading bits of its source block. -/
def signBankPrefixRoute (stride : ℕ) (target : LayerSchedule) (wire : ℕ) : AddressedGate :=
  let bit := wire % target.width
  if bit < target.literalCount then .copy (wire / target.width * stride + bit)
  else .constant false

/-- Each replicated circuit receives the literal prefix of its source block and returns its own
final register values. -/
theorem signBankPrefixRoute_contents {source target : LayerSchedule} {blocks stride : ℕ}
    (input : Fin source.literalCount → Bool)
    (args : Fin blocks → Fin target.literalCount → Bool)
    (h : ∀ (j : Fin blocks) (k : Fin target.literalCount),
      source.contents input source.depth (j.val * stride + k.val) = args j k)
    (j : Fin blocks) (k : Fin target.width) :
    let S := source.routeInto (target.replicate blocks) (signBankPrefixRoute stride target)
    S.contents input S.depth (j.val * target.width + k.val) =
      target.contents (args j) target.depth k.val := by
  intro S
  let next : Fin (target.replicate blocks).literalCount → Bool :=
    fun k => (signBankPrefixRoute stride target k.val).eval (source.contents input source.depth)
  have he : next = target.packBlocks args := by
    funext wire
    obtain ⟨slot, bit, hw⟩ := exists_block_address wire
    simp only [next, signBankPrefixRoute, LayerSchedule.packBlocks, hw, block_address_div slot bit,
      block_address_mod slot bit]
    by_cases hb : bit.val < target.literalCount
    · rw [ite_eq_left hb, dite_eq_left hb, AddressedGate.eval]
      exact h slot ⟨bit.val, hb⟩
    · rw [ite_eq_right hb, dite_eq_right hb, AddressedGate.eval]
  rw [LayerSchedule.routeInto_contents]
  change (target.replicate blocks).contents next target.depth (j.val * target.width + k.val) = _
  rw [he, target.replicate_contents args target.depth j k]

/-- Translate a circuit's literal position to the same position in its source block, using the
declared source stride. -/
theorem signBankPrefixRouter {target : List Bool → LayerSchedule} {stride : List Bool → ℕ}
    (ht : LayerDirectory target) (hs : DirectoryNat stride) :
    DirectoryRouter (fun x _ wire => signBankPrefixRoute (stride x) (target x) wire) := by
  intro shape layer wire hf _ hw
  let w := ht.width.comp hf
  let d := hs.comp hf
  let k := hw.mod w
  exact .branch (k.lt (ht.literalCount.comp hf)) (.copy (((hw.div w).mul d).add k))
    (DirectoryGate.constant false)

end RelativizedClasses
