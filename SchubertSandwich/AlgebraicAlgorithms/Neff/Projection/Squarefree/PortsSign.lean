import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.MagnitudeDirectory
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Bounds.Depth

/-! # Apply the last word's sign to all packed integer coordinate words -/

namespace RelativizedClasses

open Complexity

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Select negated or original words using the original sign of the last word. -/
def projectionSignCorrectionRoute (q wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let L := (n+1)*n
  let S := signedNegationFrame q
  let B := (wordSubtractSchedule q).width
  if wire = 0 then .copy (n * S.width + (B + (n-1)))
  else
    let j := (wire-1) % L
    let base := (j / n) * S.width
    let bit := j % n
    let offset := if wire-1 < L then 0 else B
    .copy (base + (offset + bit))

/-- Negate all words independently, then let the last original sign select one common polarity. -/
def projectionSignCorrectionSchedule (q : ℕ) : LayerSchedule :=
  let n := 2 ^ q
  ((signedNegationFrame q).replicate (n+1)).routeInto
    (wordMuxSchedule ((n+1)*n)) (projectionSignCorrectionRoute q)

private theorem projectionSignCorrection_load {q : ℕ} (values : Fin (2 ^ q + 1) → Word q) :
    let n := 2 ^ q
    let L := (n+1)*n
    let S := signedNegationFrame q
    let B := S.replicate (n+1)
    let M := wordMuxSchedule L
    let input := S.packBlocks (fun j => modularBit (values j))
    let top : Fin n := ⟨n-1, by have h := Nat.two_pow_pos q; omega⟩
    let sign := modularBit (values (Fin.last n)) top
    let stream (negative : Bool) (w : Fin L) :=
      let hi := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q)).mpr w.isLt
      let v := values ⟨w.val/n, hi⟩
      let b : Fin n := ⟨w.val%n, Nat.mod_lt _ (Nat.two_pow_pos q)⟩
      modularBit (if negative then -v else v) b
    (fun w : Fin M.literalCount =>
      (projectionSignCorrectionRoute q w.val).eval (B.contents input B.depth)) =
      wordMuxInputs sign (stream true) (stream false) := by
  intro n L S B M input top sign stream
  let W := (wordSubtractSchedule q).width
  let read := B.contents input B.depth
  have width : W + n ≤ S.width := le_max_right _ _
  have low (j : Fin (n+1)) (b : Fin n) :
      read (j.val * S.width + b.val) = modularBit (-(values j)) b := by
    let i : Fin S.width := b.castLE ((Nat.le_add_left n W).trans width)
    have step := S.replicate_contents (fun j : Fin (n+1) => modularBit (values j)) S.depth j i
    exact step.trans (signedNegationFrame_contents (values j) b).1
  have high (j : Fin (n+1)) (b : Fin n) :
      read (j.val * S.width + (W + b.val)) = modularBit (values j) b := by
    let i : Fin S.width := ⟨W + b.val, (Nat.add_lt_add_left b.isLt W).trans_le width⟩
    have step := S.replicate_contents (fun j : Fin (n+1) => modularBit (values j)) S.depth j i
    exact step.trans (signedNegationFrame_contents (values j) b).2
  have flag : read (n * S.width + (W + (n-1))) = sign := high (Fin.last n) top
  funext w
  rw [projectionSignCorrectionRoute, wordMuxInputs]
  change (if w.val = 0 then AddressedGate.copy (n*S.width + (W+(n-1)))
    else AddressedGate.copy (((w.val-1)%L/n)*S.width + ((if w.val-1<L then 0 else W) +
      (w.val-1)%L%n))).eval read = _
  by_cases hz : w.val = 0
  · rw [ite_eq_left hz, dite_eq_left hz, AddressedGate.eval, flag]
  · rw [ite_eq_right hz, dite_eq_right hz]
    by_cases h : w.val-1 < L
    · rw [ite_eq_left h, dite_eq_left h, Nat.mod_eq_of_lt h, zero_add, AddressedGate.eval]
      let j : Fin (n+1) := ⟨(w.val-1)/n, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q)).mpr h⟩
      let b : Fin n := ⟨(w.val-1)%n, Nat.mod_lt _ (Nat.two_pow_pos q)⟩
      exact low j b
    · have hlen : w.val < 1 + 2*L := w.isLt
      let i : Fin L := ⟨w.val-1-L, by omega⟩
      have hm : (w.val-1)%L = i.val := by
        have e : w.val-1 = L + i.val := by change w.val-1 = L+(w.val-1-L); omega
        rw [e, Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
      rw [ite_eq_right h, dite_eq_right h, hm, AddressedGate.eval]
      let j : Fin (n+1) := ⟨i.val/n, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q)).mpr i.isLt⟩
      let b : Fin n := ⟨i.val%n, Nat.mod_lt _ (Nat.two_pow_pos q)⟩
      exact high j b

/-- The coefficient at each address has either its original sign or the common negation. -/
theorem projectionSignCorrectionSchedule_eval {q : ℕ} (values : Fin (2 ^ q + 1) → Word q)
    (j : Fin (2 ^ q + 1)) (bit : Fin (2 ^ q)) :
    let n := 2 ^ q
    let S := signedNegationFrame q
    let top : Fin n := ⟨n-1, by have h := Nat.two_pow_pos q; omega⟩
    (projectionSignCorrectionSchedule q).circuit.eval (S.packBlocks (fun k => modularBit
      (values k)))
      ⟨j.val*n + bit.val, block_address_lt j bit⟩ =
      if modularBit (values (Fin.last n)) top then modularBit (-(values j)) bit else modularBit
        (values j) bit := by
  intro n S top
  let M := wordMuxSchedule ((n+1)*n)
  let i : Fin ((n+1)*n) := ⟨j.val*n+bit.val, block_address_lt j bit⟩
  unfold projectionSignCorrectionSchedule
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents,
    projectionSignCorrection_load,
    ← M.eval_eq_contents _ i, wordMuxSchedule_eval]
  have ed : (j.val*n+bit.val) / (2 ^ q) = j.val := block_address_div j bit
  have em : (j.val*n+bit.val) % (2 ^ q) = bit.val := block_address_mod j bit
  simp only [i, ed, em, ite_true, Bool.false_eq_true, ite_false]
  have ej (h : j.val < 2 ^ q + 1) : (⟨j.val, h⟩ : Fin (2 ^ q + 1)) = j := Fin.ext rfl
  have eb (h : bit.val < 2 ^ q) : (⟨bit.val, h⟩ : Fin (2 ^ q)) = bit := Fin.ext rfl
  have et (h : 2 ^ q - 1 < 2 ^ q) : (⟨2 ^ q - 1, h⟩ : Fin (2 ^ q)) = top := Fin.ext rfl
  simp only [ej, eb, et]
  all_goals rfl

/-- The banks' word addresses and the shared sign are computable from compact shape data. -/
theorem projectionSignCorrectionDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => projectionSignCorrectionSchedule (q x)) := by
  unfold projectionSignCorrectionSchedule
  let N := DirectoryNat.twoPow hq
  let c := DirectoryNat.constant
  let count := N.add (c 1)
  let L := count.mul N
  let S := signedNegationDirectory hq
  let B := PolynomialSystems.Berkowitz.wordSubtractDirectory hq
  apply (S.replicate count).routeInto (wordMuxDirectory L)
  intro shape layer wire hf hl hw
  let n := N.comp hf
  let len := L.comp hf
  let stride := S.width.comp hf
  let side := B.width.comp hf
  let i := hw.sub (c 1)
  let j := i.mod len
  let base := (j.div n).mul stride
  let offset := DirectoryNat.branch (i.lt len) (c 0) side
  exact .branch (hw.eq (c 0)) (.copy ((n.mul stride).add (side.add (n.sub (c 1)))))
    (.copy (base.add (offset.add (j.mod n))))

/-- A parallel negation and a three-layer selector have unary-computable depth. -/
theorem projectionSignCorrectionDepth_unary {q : List Bool → ℕ} (hq : UnaryFn q) :
    UnaryFn (fun x => (projectionSignCorrectionSchedule (q x)).depth) := by
  let c := UnaryFn.const
  let h := ((c 2).mul hq).add (c 15)
  apply h.of_eq
  intro x
  change 2*q x+15 = (0 + (1 + (wordSubtractSchedule (q x)).depth)) + (1+3)
  rw [PolynomialSystems.Berkowitz.wordSubtractSchedule_depth]
  omega

end RelativizedClasses
