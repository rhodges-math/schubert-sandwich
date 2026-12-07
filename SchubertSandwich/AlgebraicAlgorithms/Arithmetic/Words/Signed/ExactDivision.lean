import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.DivisionDirectory
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.MagnitudeDirectory
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.PackedTwoRecords

/-! # Exact quotient of two signed determinant words -/

namespace RelativizedClasses

open Complexity

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Load the two signed words into disjoint negation frames. -/
def signedDivisionNegationRoute (q wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let width := (signedNegationFrame q).width
  let i := wire % width
  if i < n then .copy (wire / width * n + i) else .constant false

/-- Retain both words beside their negations. -/
abbrev signedDivisionNegationBank (q : ℕ) : LayerSchedule :=
  (bitSource (2 * 2 ^ q)).routeInto ((signedNegationFrame q).replicate 2)
    (signedDivisionNegationRoute q)

/-- The divisor's sign selects whether both input signs need to be changed. -/
def signedDivisionSelectRoute (q wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let width := (signedNegationFrame q).width
  let original := (wordSubtractSchedule q).width
  if wire = 0 then .copy (width + original + (n - 1))
  else
    let k := wire - 1
    let i := k % (2 * n)
    let offset := if k < 2 * n then 0 else original
    .copy (i / n * width + offset + i % n)

/-- Route the common sign-adjusted dividend and divisor into the positive-divisor circuit. -/
abbrev signedDivisionSelectFrame (q : ℕ) : LayerSchedule :=
  (signedDivisionNegationBank q).routeInto (wordMuxSchedule (2 * 2 ^ q))
    (signedDivisionSelectRoute q)

/-- The exact quotient handles both signs of the nonzero divisor. -/
abbrev signedExactDivisionSchedule (q width : ℕ) : LayerSchedule :=
  (signedDivisionSelectFrame q).routeInto (parallelDivisionSchedule q width) AddressedGate.copy

private def signedDivisionOperand {q : ℕ} (a b : Word q) (slot : Fin 2) : Word q :=
  if slot.val = 0 then a else b

private theorem signedDivisionNegationRoute_load {q : ℕ} (a b : Word q) :
    let S := signedNegationFrame q
    let input := carryInputs (modularBit a) (modularBit b)
    (fun i : Fin (S.replicate 2).literalCount => (signedDivisionNegationRoute q i.val).eval
      ((bitSource (2 * 2 ^ q)).contents input 0)) =
      S.packBlocks (fun slot => modularBit (signedDivisionOperand a b slot)) := by
  intro S input
  funext i
  obtain ⟨slot, bit, he⟩ := exists_block_address i
  have hroute : signedDivisionNegationRoute q i.val =
      if bit.val < 2 ^ q then .copy (slot.val * 2 ^ q + bit.val) else .constant false := by
    change (if i.val % S.width < 2 ^ q then
      AddressedGate.copy (i.val / S.width * 2 ^ q + i.val % S.width) else .constant false) = _
    rw [he, block_address_div slot bit, block_address_mod slot bit]
  rw [hroute]
  simp only [he, block_address_div slot bit, block_address_mod slot bit, LayerSchedule.packBlocks]
  by_cases h : bit.val < 2 ^ q
  · change (if bit.val < 2 ^ q then AddressedGate.copy (slot.val * 2 ^ q + bit.val)
      else .constant false).eval ((bitSource _).contents input 0) =
      if h : bit.val < 2 ^ q then modularBit (signedDivisionOperand a b slot) ⟨bit.val,
        h⟩ else false
    rw [ite_eq_left h, dite_eq_left h, AddressedGate.eval]
    let j : Fin (2 ^ q) := ⟨bit.val, h⟩
    by_cases z : slot.val = 0
    · simpa only [signedDivisionOperand, z, ite_true, zero_mul, zero_add] using
        bitSource_carryInputs_first (modularBit a) (modularBit b) j
    · have o : slot.val = 1 := by have h := slot.isLt; omega
      simpa only [signedDivisionOperand, o, Nat.one_ne_zero, ite_false, one_mul] using
        bitSource_carryInputs_second (modularBit a) (modularBit b) j
  · change (if bit.val < 2 ^ q then AddressedGate.copy _ else .constant false).eval _ =
      if h : bit.val < 2 ^ q then modularBit (signedDivisionOperand a b slot) ⟨bit.val,
        h⟩ else false
    rw [ite_eq_right h, dite_eq_right h, AddressedGate.eval]

private theorem signedDivisionNegationBank_bit {q : ℕ} (a b : Word q)
    (slot : Fin 2) (bit : Fin (2 ^ q)) (original : Bool) :
    let F := signedDivisionNegationBank q
    let W := (wordSubtractSchedule q).width
    F.contents (carryInputs (modularBit a) (modularBit b)) F.depth
      (slot.val * (signedNegationFrame q).width + (if original then W + bit.val else bit.val)) =
      modularBit (if original then signedDivisionOperand a b slot else -signedDivisionOperand a
        b slot) bit := by
  intro F W
  let S := signedNegationFrame q
  rw [LayerSchedule.routeInto_contents, signedDivisionNegationRoute_load]
  have hi : bit.val < W := bit.isLt.trans_le (wordSubtractSchedule q).resultCount_le
  have hr : W + bit.val < S.width := by
    exact (Nat.add_lt_add_left bit.isLt W).trans_le (le_max_right _ _)
  have hs : bit.val < S.width :=
    hi.trans ((Nat.lt_add_of_pos_right (Nat.two_pow_pos q)).trans_le (le_max_right _ _))
  cases original
  · rw [ite_eq_right (by decide : ¬ false = true), ite_eq_right (by decide : ¬ false = true)]
    let j : Fin S.width := ⟨bit.val, hs⟩
    change (S.replicate 2).contents _ S.depth (slot.val * S.width + j.val) = _
    rw [S.replicate_contents (fun slot => modularBit (signedDivisionOperand a b slot))
      S.depth slot j]
    exact (signedNegationFrame_contents (signedDivisionOperand a b slot) bit).1
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    let j : Fin S.width := ⟨W + bit.val, hr⟩
    change (S.replicate 2).contents _ S.depth (slot.val * S.width + j.val) = _
    rw [S.replicate_contents (fun slot => modularBit (signedDivisionOperand a b slot))
      S.depth slot j]
    exact (signedNegationFrame_contents (signedDivisionOperand a b slot) bit).2

private def signedDivisionHighBit (q : ℕ) : Fin (2 ^ q) :=
  ⟨2 ^ q - 1, by have h := Nat.two_pow_pos q; omega⟩

private theorem signedDivisionSelectRoute_load {q : ℕ} (a b : Word q) :
    let F := signedDivisionNegationBank q
    let n := 2 ^ q
    let input := carryInputs (modularBit a) (modularBit b)
    let select := modularBit b (signedDivisionHighBit q)
    (fun i : Fin (wordMuxSchedule (2 * n)).literalCount =>
      (signedDivisionSelectRoute q i.val).eval (F.contents input F.depth)) =
      wordMuxInputs select (carryInputs (modularBit (-a)) (modularBit (-b)))
        (carryInputs (modularBit a) (modularBit b)) := by
  intro F n input select
  let S := signedNegationFrame q
  let W := (wordSubtractSchedule q).width
  have haddr (i : Fin (2 * n)) (original : Bool) :
      F.contents input F.depth (i.val / n * S.width + (if original then W else 0) + i.val % n) =
        if original then carryInputs (modularBit a) (modularBit b) i
        else carryInputs (modularBit (-a)) (modularBit (-b)) i := by
    obtain ⟨slot, k, he⟩ := exists_block_address i
    have hi : i.val / n = slot.val := he ▸ block_address_div slot k
    have hk : i.val % n = k.val := he ▸ block_address_mod slot k
    have pack (u v : Word q) :
        carryInputs (modularBit u) (modularBit v) i = modularBit (signedDivisionOperand u v
          slot) k := by
      by_cases hz : slot.val = 0
      · have h : i.val = k.val := by simp only [he, hz, zero_mul, zero_add]
        change (if x : i.val < n then modularBit u ⟨i.val, x⟩ else modularBit v ⟨i.val - n,
          by omega⟩) = _
        have hv : i.val < n := h ▸ k.isLt
        rw [dite_eq_left hv, signedDivisionOperand, ite_eq_left hz]
        exact congrArg (modularBit u) (Fin.ext h)
      · have ho : slot.val = 1 := by have h := slot.isLt; omega
        have h : i.val = n + k.val := by simp only [he, ho, one_mul]
        change (if x : i.val < n then modularBit u ⟨i.val, x⟩ else modularBit v ⟨i.val - n,
          by omega⟩) = _
        rw [dite_eq_right (by omega), signedDivisionOperand, ite_eq_right hz]
        exact congrArg (modularBit v) (Fin.ext (by change i.val - n = k.val; omega))
    rw [hi, hk]
    cases original
    · simp only [Bool.false_eq_true, ite_false, add_zero, pack]
      exact (signedDivisionNegationBank_bit a b slot k false).trans (by
        simp only [Bool.false_eq_true, ite_false, signedDivisionOperand]
        split <;> rfl)
    · simp only [ite_true, pack]
      simpa only [ite_true, Nat.add_assoc, F, input, S, W] using signedDivisionNegationBank_bit
        a b slot k true
  funext i
  unfold signedDivisionSelectRoute wordMuxInputs
  by_cases z : i.val = 0
  · rw [ite_eq_left z, dite_eq_left z, AddressedGate.eval]
    simpa only [show (1 : Fin 2).val = 1 from rfl, one_mul, ite_true, signedDivisionOperand,
      signedDivisionHighBit, Nat.add_assoc, Nat.one_ne_zero, ite_false, select, F, input] using
      signedDivisionNegationBank_bit a b 1 (signedDivisionHighBit q) true
  · rw [ite_eq_right z, dite_eq_right z, AddressedGate.eval]
    by_cases h : i.val - 1 < 2 * n
    · rw [dite_eq_left h, ite_eq_left h, Nat.mod_eq_of_lt h]
      simpa only [Bool.false_eq_true, ite_false] using haddr ⟨i.val - 1, h⟩ false
    · have hi : i.val < 1 + 2 * (2 * n) := i.isLt
      have hmod : (i.val - 1) % (2 * n) = i.val - 1 - 2 * n := by
        conv_lhs => rw [show i.val - 1 = 2 * n + (i.val - 1 - 2 * n) by omega]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      change F.contents input F.depth _ = _
      rw [dite_eq_right h, ite_eq_right h, hmod]
      simpa only [ite_true] using haddr ⟨i.val - 1 - 2 * n, by omega⟩ true

/-- If the dividend is an exact multiple, the circuit returns the mathematical quotient. -/
theorem signedExactDivisionSchedule_eval {q width : ℕ}
    (hwidth : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q) (a b quotient : ℤ)
    (hb : b ≠ 0) (hbwidth : b.natAbs ≤ 2 ^ width)
    (hbfits : signedWordFits (2 ^ q) b) (ha : |(a : ℝ)| ≤ (2 : ℝ) ^ width)
    (he : b * quotient = a) (i : Fin (2 ^ q)) :
    (signedExactDivisionSchedule q width).circuit.eval
      (carryInputs (modularBit (a : Word q)) (modularBit (b : Word q))) i =
        modularBit (quotient : Word q) i := by
  let F := signedDivisionSelectFrame q
  let D := parallelDivisionSchedule q width
  let input := carryInputs (modularBit (a : Word q)) (modularBit (b : Word q))
  let c := if b < 0 then -a else a
  let d := if b < 0 then -b else b
  have hroute (j : Fin (2 * 2 ^ q)) : F.contents input F.depth j.val =
      carryInputs (modularBit (c : Word q)) (modularBit (d : Word q)) j := by
    rw [LayerSchedule.routeInto_contents, signedDivisionSelectRoute_load,
      ← LayerSchedule.eval_eq_contents,
      wordMuxSchedule_eval]
    rw [show modularBit (b : Word q) (signedDivisionHighBit q) = decide (b < 0) from
      modularBit_sign_width (Nat.two_pow_pos q) hbfits]
    by_cases h : b < 0 <;> simp [h, c, d]
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change D.contents (fun j => F.contents input F.depth j.val) D.depth i.val = _
  have hpacked : (fun j : Fin D.literalCount => F.contents input F.depth j.val) =
      carryInputs (modularBit (c : Word q)) (modularBit (d : Word q)) := funext hroute
  rw [hpacked]
  have hd₀ : 0 < d := by dsimp [d]; split <;> omega
  have hd : d.natAbs ≤ 2 ^ width := by dsimp [d]; split <;> simpa using hbwidth
  have hc : |(c : ℝ)| ≤ (2 : ℝ) ^ width := by dsimp [c]; split <;> simpa using ha
  have hquot : c / d = quotient := by
    rw [show c = d * quotient by by_cases h : b < 0 <;> simp [c, d, h, he]]
    exact Int.mul_ediv_cancel_left _ hd₀.ne'
  have heval := parallelDivisionSchedule_eval hwidth c d hd₀ hd hc i
  rw [hquot] at heval
  exact (D.eval_eq_contents (carryInputs (modularBit (c : Word q)) (modularBit (d : Word q)))
    i).symm.trans heval

/-- Signed-division preparation adds a constant number of addressed routing layers. -/
theorem signedExactDivisionDirectory {q width : List Bool → ℕ} (hq : UnaryFn q)
    (hw : DirectoryNat width) : LayerDirectory (fun x => signedExactDivisionSchedule (q x)
      (width x)) := by
  let N := DirectoryNat.twoPow hq
  let c := DirectoryNat.constant
  let pair := (c 2).mul N
  let S := signedNegationDirectory hq
  have A : LayerDirectory (fun x => signedDivisionNegationBank (q x)) := by
    apply (LayerDirectory.source pair).routeInto (S.replicate (c 2))
    intro shape layer wire hs _ hi
    let n := N.comp hs
    let w := S.width.comp hs
    let i := hi.mod w
    exact .branch (i.lt n) (.copy (((hi.div w).mul n).add i)) (DirectoryGate.constant false)
  have B : LayerDirectory (fun x => signedDivisionSelectFrame (q x)) := by
    apply A.routeInto (wordMuxDirectory pair)
    intro shape layer wire hs _ hi
    let n := N.comp hs
    let w := S.width.comp hs
    let orig := (PolynomialSystems.Berkowitz.wordSubtractDirectory hq).width.comp hs
    let k := hi.sub (c 1)
    let z := k.mod (pair.comp hs)
    let offset := DirectoryNat.branch (k.lt (pair.comp hs)) (c 0) orig
    exact .branch (hi.eq (c 0)) (.copy ((w.add orig).add (n.sub (c 1))))
      (.copy ((((z.div n).mul w).add offset).add (z.mod n)))
  apply B.routeInto (parallelDivisionDirectory hq hw)
  intro shape layer wire hs hl hi
  exact .copy hi

end RelativizedClasses
