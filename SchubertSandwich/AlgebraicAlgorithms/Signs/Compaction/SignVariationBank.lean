import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignSummaryAppendCorrect
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.BankDirectory
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.PackedTwoRecords
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Product.Arms

/-! # A uniform reduction of ordered optional signs -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Keep a presence bit and a positive-sign bit for each optional sign. -/
def signVariationInputs {q : ℕ} (signs : Fin (2 ^ q) → Option Bool) : Fin (2 * 2 ^ q) → Bool :=
  carryInputs (fun i => (signs i).isSome) (fun i => (signs i).getD false)

/-- A singleton has zero changes and both endpoint flags equal to its sign. -/
def signVariationInputRoute (q wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let s := (signSummaryAppendSchedule q).width
  let block := wire / s
  let slot := wire % s
  if slot = n then .copy block
  else if slot = n + 1 ∨ slot = n + 2 then .copy (n + block)
  else .constant false

/-- Read all signs in order and omit zeros in a balanced reduction. -/
abbrev signVariationSchedule (q : ℕ) : LayerSchedule :=
  (bitSource (2 * 2 ^ q)).routeInto
    (encodedProductBank (2 ^ q + 3) q (signSummaryAppendSchedule q) rfl) (signVariationInputRoute q)

private theorem singletonBits {q : ℕ} (sign : Option Bool) (i : Fin (2 ^ q + 3)) :
    signSummaryBits (SignSummary.ofSign (R := Word q) sign) i =
      if i.val = 2 ^ q then sign.isSome
      else if i.val = 2 ^ q + 1 ∨ i.val = 2 ^ q + 2 then sign.getD false else false := by
  have hi := i.isLt
  by_cases h : i.val < 2 ^ q
  · unfold signSummaryBits
    rw [dite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
    cases sign <;> simp [SignSummary.ofSign, SignSummary.count, modularBit]
  · unfold signSummaryBits
    rw [dite_eq_right h]
    have hm : i.val = 2 ^ q ∨ i.val = 2 ^ q + 1 ∨ i.val = 2 ^ q + 2 := by omega
    rcases hm with hm | hm | hm
    · cases sign <;> simp [hm, signSummaryField, SignSummary.ofSign]
    · cases sign <;> simp [hm, signSummaryField, SignSummary.ofSign]
    · cases sign <;> simp [hm, signSummaryField, SignSummary.ofSign]

private theorem signVariationInputRoute_load {q : ℕ} (signs : Fin (2 ^ q) → Option Bool) :
    let S := signSummaryAppendSchedule q
    let values := fun k : ℕ => SignSummary.ofSign (R := Word q)
      (if h : k < 2 ^ q then signs ⟨k, h⟩ else none)
    (fun i : Fin (2 ^ q * S.width) => (signVariationInputRoute q i.val).eval
      ((bitSource _).contents (signVariationInputs signs) 0)) =
      encodedProductInputs (t := q) S rfl signSummaryBits values 1 := by
  intro S values
  funext wire
  obtain ⟨slot, bit, he⟩ := exists_block_address wire
  have hroute : signVariationInputRoute q wire.val =
      (if bit.val = 2 ^ q then AddressedGate.copy slot.val
      else if bit.val = 2 ^ q + 1 ∨ bit.val = 2 ^ q + 2 then .copy (2 ^ q + slot.val)
      else .constant false) := by
    change (if wire.val % S.width = 2 ^ q then AddressedGate.copy (wire.val / S.width)
      else if wire.val % S.width = 2 ^ q + 1 ∨ wire.val % S.width = 2 ^ q + 2
        then .copy (2 ^ q + wire.val / S.width) else .constant false) = _
    rw [he, block_address_div slot bit, block_address_mod slot bit]
  rw [hroute]
  simp only [encodedProductInputs, LayerSchedule.packBlocks, he,
    block_address_div slot bit, block_address_mod slot bit]
  change _ = if h : bit.val < 2 * (2 ^ q + 3) then
    carryInputs (signSummaryBits (values slot.val)) (signSummaryBits 1) ⟨bit.val, h⟩ else false
  have hv : values slot.val = SignSummary.ofSign (R := Word q) (signs slot) := by
    simp only [values, dite_eq_left slot.isLt]
  rw [hv]
  by_cases h : bit.val < 2 ^ q + 3
  · have hs : bit.val < 2 * (2 ^ q + 3) := by omega
    rw [dite_eq_left hs, carryInputs, dite_eq_left h, singletonBits]
    by_cases h₀ : bit.val = 2 ^ q
    · rw [ite_eq_left h₀, ite_eq_left h₀, AddressedGate.eval]
      exact bitSource_carryInputs_first _ _ slot
    · rw [ite_eq_right h₀, ite_eq_right h₀]
      by_cases h₁ : bit.val = 2 ^ q + 1 ∨ bit.val = 2 ^ q + 2
      · rw [ite_eq_left h₁, ite_eq_left h₁, AddressedGate.eval]
        exact bitSource_carryInputs_second _ _ slot
      · rw [ite_eq_right h₁, ite_eq_right h₁, AddressedGate.eval]
  · have hz : bit.val ≠ 2 ^ q := by omega
    have ht : ¬ (bit.val = 2 ^ q + 1 ∨ bit.val = 2 ^ q + 2) := by omega
    rw [ite_eq_right hz, ite_eq_right ht, AddressedGate.eval]
    by_cases hs : bit.val < 2 * (2 ^ q + 3)
    · rw [dite_eq_left hs, carryInputs, dite_eq_right h]
      let k : Fin (2 ^ q + 3) := ⟨bit.val - (2 ^ q + 3), by omega⟩
      change false = signSummaryBits (SignSummary.ofSign (R := Word q) none) k
      simpa using (singletonBits (q := q) none k).symm
    · rw [dite_eq_right hs]

/-- The low count word is the exact sign variation reduced into the output word. -/
theorem signVariationSchedule_eval {q : ℕ} (signs : Fin (2 ^ q) → Option Bool) (i : Fin (2 ^ q)) :
    (signVariationSchedule q).circuit.eval (signVariationInputs signs)
      (i.castLE (Nat.le_add_right _ _)) = modularBit (signVariation (List.ofFn signs) : Word
        q) i := by
  let S := signSummaryAppendSchedule q
  let B := encodedProductBank (2 ^ q + 3) q S rfl
  let values := fun k : ℕ => SignSummary.ofSign (R := Word q)
    (if h : k < 2 ^ q then signs ⟨k, h⟩ else none)
  have hsample : (List.range (2 ^ q)).map values =
      (List.ofFn signs).map (SignSummary.ofSign (R := Word q)) := by
    apply List.ext_getElem
    · simp
    · intro k hleft _
      have hk : k < 2 ^ q := by simpa only [List.length_map, List.length_range] using hleft
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, values, dite_eq_left hk]
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents,
    signVariationInputRoute_load,
    ← B.eval_eq_contents]
  rw [encodedProductBank_eval (Nat.zero_lt_succ (2 ^ q + 2)) S rfl rfl signSummaryBits values 1
    (fun a b j => signSummaryAppendSchedule_eval a b j), signSummaryBits_count, hsample,
    SignSummary.count_signs_word]

/-- The input fields and all balanced sign-combining rounds have compact directories. -/
theorem signVariationDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => signVariationSchedule (q x)) := by
  let n := DirectoryNat.twoPow hq
  let c := DirectoryNat.constant
  let S := signSummaryAppendDirectory hq
  apply (LayerDirectory.source ((c 2).mul n)).routeInto
    (S.encodedProductBank (n.add (c 3)) hq fun _ => rfl)
  intro shape layer wire hs _ hw
  let width := S.width.comp hs
  let b := hw.div width
  let i := hw.mod width
  let w := n.comp hs
  exact .branch (i.eq w) (.copy b)
    (.branch ((i.eq (w.add (c 1))).or (i.eq (w.add (c 2)))) (.copy (w.add b))
      (DirectoryGate.constant false))

end RelativizedClasses
