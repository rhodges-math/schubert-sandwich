import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Network.Core
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Construction.Vector

/-! # Every physical pair sees two packed tables and the original query bank -/

namespace RelativizedClasses

open PolynomialSystems

variable {q slots aux t c m D wordStart levels r : ℕ}

/-- The selected pair inputs preserve the packed left and right child tables at their designated
positions. -/
theorem recoveryPairInput_children {l n : ℕ} (S : LayerSchedule) (input : Fin S.literalCount → Bool)
    (j : ℕ) (pL : Fin l → Fin (2 ^ r) → SignType) (eL : Fin l → Fin (2 ^ r) → Fin 3)
    (pR : Fin n → Fin (2 ^ r) → SignType) (eR : Fin n → Fin (2 ^ r) → Fin 3) :
    let L := recoveryPairLayout q r slots aux
    let width := L.childWidth
    let cols := 2 ^ (levels - (r + 1))
    let args (i : Fin L.seed.literalCount) :=
      signMergePairArguments width cols (S.contents input S.depth) j i.val
    RecoveryChildPacked (S.contents input S.depth) ((2 * j) * width) slots pL eL →
    RecoveryChildPacked (S.contents input S.depth) ((2 * j + 1) * width) slots pR eR →
    RecoveryChildPacked (L.seed.contents args 0) 0 slots pL eL ∧
      RecoveryChildPacked (L.seed.contents args 0) width slots pR eR := by
  intro L width cols args hL hR
  constructor
  · apply hL.shift
    intro b
    rw [Nat.zero_add, bitSource_contents (i := ⟨b.val, b.isLt.trans_le (by
      change width ≤ 2 * width + aux; omega)⟩)]
    exact signMergePairArguments_left cols (S.contents input S.depth) j b
  · apply hR.shift
    intro b
    rw [bitSource_contents (i := ⟨width + b.val, by
      have hb : b.val < width := b.isLt
      change width + b.val < 2 * width + aux
      omega⟩)]
    exact signMergePairArguments_right cols (S.contents input S.depth) j b

/-- The shared query words have the same relative addresses in every pair. -/
theorem recoveryPairInput_word (hr : r < levels)
    (seed : Fin (2 ^ levels * (recoveryPairLayout q 0 slots aux).childWidth + aux) → Bool)
    (j : Fin (2 ^ (levels - (r + 1)))) (i : Fin aux) :
    let frame := fun k => (recoveryPairLayout q k slots aux).childWidth
    let pair := recoveryNetworkPair q slots aux t c m D wordStart
    let S := recoverySignNetwork q slots aux t c m D wordStart levels r
    let input := signMergeNetworkInputs levels aux frame pair r seed
    let L := recoveryPairLayout q r slots aux
    let args (b : Fin L.seed.literalCount) :=
      signMergePairArguments L.childWidth (2 ^ (levels - (r + 1))) (S.contents input S.depth)
        j.val b.val
    L.seed.contents args 0 (2 * L.childWidth + i.val) =
      seed ⟨2 ^ levels * frame 0 + i.val, Nat.add_lt_add_left i.isLt _⟩ := by
  intro frame pair S input L args
  let idx : Fin (2 * L.childWidth + aux) := ⟨2 * L.childWidth + i.val, Nat.add_lt_add_left i.isLt _⟩
  have hBit : L.seed.contents args 0 (2 * L.childWidth + i.val) = args idx :=
    bitSource_contents args idx
  refine hBit.trans ?_
  exact signMergeNetwork_pair_aux frame pair hr input j i

end RelativizedClasses
