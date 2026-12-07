import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Power
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.SylvesterGramPencilBank

/-! # A balanced product of the powers for one query matrix entry -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Pass each factor's sign bits and supply true padding for the remaining two bits of its
record. -/
def recoveryCharacterRoute (wire : ℕ) : AddressedGate :=
  if wire % 4 < 2 then .copy wire else .constant true

/-- Each block first evaluates one ternary power. Its result is one factor of the character. -/
abbrev recoveryCharacterSchedule (k : ℕ) : LayerSchedule :=
  (recoveryPowerSchedule.replicate (2 ^ k)).routeInto (sturmSignReduction k) recoveryCharacterRoute

/-- Pack each sign with its ternary exponent for the character-product circuit. -/
def recoveryCharacterInputs {k : ℕ} (s : Fin (2 ^ k) → SignType) (e : Fin (2 ^ k) → Fin 3) :
    Fin (recoveryCharacterSchedule k).literalCount → Bool :=
  recoveryPowerSchedule.packBlocks (fun i => carryInputs (recoverySignCode (s i))
    (recoveryExponentCode (e i)))

/-- The character schedule returns the encoded product of the signs raised to their ternary
exponents. -/
theorem recoveryCharacterSchedule_eval {k : ℕ} (s : Fin (2 ^ k) → SignType) (e : Fin
    (2 ^ k) → Fin 3)
    (bit : Fin 2) :
    (recoveryCharacterSchedule k).circuit.eval (recoveryCharacterInputs s e) bit =
      sturmSignBit (∏ i, s i ^ (e i).val) bit := by
  let P := recoveryPowerSchedule
  let S := P.replicate (2 ^ k)
  let T := sturmSignReduction k
  let input := recoveryCharacterInputs s e
  let factors := fun i : ℕ => if h : i < 2 ^ k then s ⟨i, h⟩ ^ (e ⟨i, h⟩).val else 1
  let args : Fin T.literalCount → Bool := fun j =>
    (recoveryCharacterRoute j.val).eval (S.contents input S.depth)
  have hInputs : args = sturmSignReductionInputs factors := by
    funext j
    let i : Fin (2 ^ k) := ⟨j.val / 4, (Nat.div_lt_iff_lt_mul (by decide)).2 j.isLt⟩
    let b : Fin P.width := ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩
    have hj : j.val = i.val * P.width + b.val := by
      dsimp only [i, b, P]
      omega
    let powers := fun i : Fin (2 ^ k) => carryInputs (recoverySignCode (s i)) (recoveryExponentCode
      (e i))
    let parts := fun i : Fin (2 ^ k) =>
      carryInputs (sturmSignBit (factors i.val)) (sturmSignBit 1)
    change (recoveryCharacterRoute j.val).eval (S.contents input S.depth) =
      sturmSignProductSchedule.packBlocks parts j
    have hj' : j = ⟨i.val * 4 + b.val, block_address_lt i b⟩ := Fin.ext hj
    rw [hj', LayerSchedule.packBlocks_at]
    have hb4 : b.val < 4 := b.isLt
    simp only [sturmSignProductSchedule, hb4, dite_true]
    have hbmod : (i.val * P.width + b.val) % 4 = b.val := block_address_mod i b
    rw [recoveryCharacterRoute, hbmod]
    by_cases hb : b.val < 2
    · let b' : Fin 2 := ⟨b.val, hb⟩
      rw [ite_eq_left hb, AddressedGate.eval]
      change (P.replicate (2 ^ k)).contents (P.packBlocks powers) P.depth (i.val * P.width
        + b.val) = _
      rw [P.replicate_contents powers]
      change P.contents (powers i) P.depth b'.val = parts i ⟨b.val, hb4⟩
      rw [← P.eval_eq_contents (powers i) b', recoveryPowerSchedule_eval]
      simp [parts, carryInputs, hb, factors, b']
    · rw [ite_eq_right hb, AddressedGate.eval]
      simp [parts, carryInputs, hb, sturmSignBit, sturmOptionalSign]
  have hProd : ((List.range (2 ^ k)).map factors).prod = ∏ i : Fin (2 ^ k), s i ^ (e i).val := by
    have he : (List.range (2 ^ k)).map factors = List.ofFn (fun i : Fin (2 ^ k) => s i ^
      (e i).val) := by
      apply List.ext_getElem
      · simp
      · intro j hl hr
        have hj : j < 2 ^ k := by simpa only [List.length_ofFn] using hr
        simp [factors, hj]
    rw [he, List.prod_ofFn]
  calc
    _ = T.contents args T.depth bit.val := by
      rw [(recoveryCharacterSchedule k).eval_eq_contents input bit]
      exact congrFun (S.routeInto_contents T recoveryCharacterRoute input) bit.val
    _ = sturmSignBit (∏ i, s i ^ (e i).val) bit := by
      rw [hInputs, ← T.eval_eq_contents (sturmSignReductionInputs factors) bit,
        sturmSignReduction_eval, hProd]

/-- The character-product schedule has a polynomial-time directory from the leaf exponent. -/
theorem recoveryCharacterScheduleDirectory {k : List Bool → ℕ} (hk : UnaryFn k) :
    LayerDirectory (fun x => recoveryCharacterSchedule (k x)) := by
  apply (recoveryPowerScheduleDirectory.replicate (DirectoryNat.twoPow hk)).routeInto
    (sturmSignReductionDirectory hk)
  intro shape layer wire _ _ hw
  exact .branch ((hw.mod (.constant 4)).lt (.constant 2)) (.copy hw) (.constant true)

end RelativizedClasses
