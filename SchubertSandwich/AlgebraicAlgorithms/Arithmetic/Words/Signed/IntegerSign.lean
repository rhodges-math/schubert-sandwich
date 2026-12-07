import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.SpecializedReadProduct
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.WordZero

/-! # Presence and positivity read from one signed integer word -/

namespace RelativizedClasses

open Complexity

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The initial flags are nonzero and negative. The circuit returns nonzero and positive. -/
def signedWordSignGate (layer wire : ℕ) : AddressedGate :=
  if wire = 0 then .copy 0
  else if layer = 0 then .neg 1 else .conj 0 1

/-- Convert the nonzero and negative flags into nonzero and positive flags in two layers. -/
abbrev signedWordSignOutput : LayerSchedule where
  literalCount := 2
  resultCount := 2
  depth := 2
  width := 2
  literalCount_le := le_rfl
  resultCount_le := le_rfl
  gate := signedWordSignGate

/-- The OR tree computes the presence flag, while retaining the saved high sign bit. -/
abbrev signedWordSignFrame (q : ℕ) : LayerSchedule :=
  let n := 2 ^ q
  let B := balancedDisjunction q
  (bitSource n).routeInto (B.carryAlong 1)
    (B.carryRoute AddressedGate.copy (fun _ => .copy (n - 1)))

/-- Return the two-bit sign representation consumed by the balanced sign product. -/
abbrev signedWordSignSchedule (q : ℕ) : LayerSchedule :=
  (signedWordSignFrame q).routeInto signedWordSignOutput
    (fun i => if i = 0 then .copy 0 else .copy (2 ^ q))

private theorem signedWordSignOutput_eval (left right : Bool) (i : Fin 2) :
    signedWordSignOutput.circuit.eval (fun j => if j.val = 0 then left else right) i =
      if i.val = 0 then left else left && !right := by
  cases left <;> cases right <;> fin_cases i <;> decide

private theorem signedWordSignFrame_read {q : ℕ} (z : ℤ) (hz : signedWordFits (2 ^ q) z) :
    let B := signedWordSignFrame q
    let input := modularBit (z : Word q)
    B.contents input B.depth 0 = decide (z ≠ 0) ∧
      B.contents input B.depth (2 ^ q) = decide (z < 0) := by
  intro B input
  let A := bitSource (2 ^ q)
  let S := balancedDisjunction q
  let b : Fin (2 ^ q) := ⟨2 ^ q - 1, by have h := Nat.two_pow_pos q; omega⟩
  have hcore : (fun i : Fin S.literalCount => (AddressedGate.copy i.val).eval (A.contents
    input 0)) =
      input := funext (bitSource_contents input)
  have hkeep : (fun i : Fin 1 => (AddressedGate.copy (2 ^ q - 1)).eval (A.contents input 0)) =
      fun _ => decide (z < 0) := by
    funext i
    rw [AddressedGate.eval, show 2 ^ q - 1 = b.val from rfl, bitSource_contents input b]
    exact modularBit_sign_width (Nat.two_pow_pos q) hz
  rw [LayerSchedule.routeCarryAlong_contents, hcore, hkeep]
  constructor
  · rw [S.carryAlong_core _ _ (Nat.two_pow_pos q)]
    change S.contents input S.depth ((0 : Fin 1).val) = _
    rw [← S.eval_eq_contents, balancedDisjunction_eval]
    exact decide_eq_decide.mpr (exists_modularBit_intCast_iff (Nat.two_pow_pos q) hz)
  · exact S.carryAlong_retained _ _ le_rfl (0 : Fin 1)

/-- A fitting word's two-bit output equals the exact integer sign. -/
theorem signedWordSignSchedule_eval {q : ℕ} (z : ℤ) (hz : signedWordFits (2 ^ q) z) (i : Fin 2) :
    (signedWordSignSchedule q).circuit.eval (modularBit (z : Word q)) i =
      sturmSignBit (SignType.sign z) i := by
  let B := signedWordSignFrame q
  let S := signedWordSignOutput
  let inp := modularBit (z : Word q)
  obtain ⟨h₀, h₁⟩ := signedWordSignFrame_read z hz
  have pack : (fun j : Fin S.literalCount =>
      (if j.val = 0 then AddressedGate.copy 0 else .copy (2 ^ q)).eval (B.contents inp B.depth)) =
      fun j => if j.val = 0 then decide (z ≠ 0) else decide (z < 0) := by
    funext j
    by_cases h : j.val = 0
    · rw [ite_eq_left h, ite_eq_left h, AddressedGate.eval, h₀]
    · rw [ite_eq_right h, ite_eq_right h, AddressedGate.eval, h₁]
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, pack, ← S.eval_eq_contents,
    signedWordSignOutput_eval]
  rcases lt_trichotomy z 0 with hn | he | hp
  · simp [sign_neg hn, hn, hn.ne, sturmSignBit, sturmOptionalSign]
  · subst z
    simp [sturmSignBit, sturmOptionalSign]
  · simp [sign_pos hp, hp.ne', hp.not_gt, sturmSignBit, sturmOptionalSign]

/-- All instructions use the OR directory and the fixed sign output gates. -/
theorem signedWordSignDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => signedWordSignSchedule (q x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  have f : LayerDirectory (fun x => signedWordSignFrame (q x)) := by
    apply (LayerDirectory.source n).routeCarryAlong (balancedDisjunctionDirectory hq) (c 1)
    · intro shape layer wire hs _ hw
      exact .copy hw
    · intro shape layer wire hs _ hw
      exact .copy ((n.comp hs).sub (c 1))
  have output : LayerDirectory (fun _ => signedWordSignOutput) := by
    refine ⟨c 2, c 2, c 2, c 2, ?_⟩
    intro shape layer wire hs hl hw
    exact .branch (hw.eq (c 0)) (.copy (c 0))
      (.branch (hl.eq (c 0)) (.neg (c 1)) (.conj (c 0) (c 1)))
  apply f.routeInto output
  intro shape layer wire hs _ hw
  exact .branch (hw.eq (c 0)) (.copy (c 0)) (.copy (n.comp hs))

end RelativizedClasses