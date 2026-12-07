import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Newton.Determinants
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.BroadcastFamily

/-! # A shared bank for a Newton coefficient's two determinants -/

namespace RelativizedClasses

open Complexity PolynomialSystems Matrix

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private def newtonPairColumn (degree slot arm : ℕ) : ℕ :=
  if arm = 0 then slot else (degree + 1) * 2

/-- The numerator and common determinant run on the same moment records. -/
abbrev newtonDeterminantPair (q degree slot : ℕ) : LayerSchedule :=
  broadcastFamily (fun arm => newtonDeterminantSchedule q degree (newtonPairColumn degree
    slot arm)) 2

/-- Both addressed copies have compact directories. -/
theorem newtonDeterminantPairDirectory {q degree slot : List Bool → ℕ}
    (hq : UnaryFn q) (hd : DirectoryNat degree) (hs : DirectoryNat slot) :
    LayerDirectory (fun x => newtonDeterminantPair (q x) (degree x) (slot x)) := by
  let c := DirectoryNat.constant
  refine broadcastFamilyDirectory
    (family := fun x arm => newtonDeterminantSchedule (q x) (degree x) (newtonPairColumn (degree x)
      (slot x) arm))
    (c 2) (newtonDeterminantDirectory hq hd hs) ?_
  intro shape arm layer wire hf ha hl hw
  let col := DirectoryNat.branch (ha.eq (c 0)) (hs.comp hf) (((hd.comp hf).add (c 1)).mul (c 2))
  exact (newtonDeterminantDirectory (hq.comp hf) (hd.comp hf) col).router id_mem_FP hl hw

private theorem newtonDeterminantWord_le_width (q degree slot : ℕ) :
    2 ^ q ≤ (newtonDeterminantSchedule q degree slot).width := by
  have even : Even ((degree + 1) * 2) := ⟨degree + 1, by omega⟩
  unfold newtonDeterminantSchedule PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule
  rw [ite_eq_left even]
  exact (le_max_right _ _).trans (le_max_right _ _)

/-- Read the exact replacement determinant and the exact common determinant from their bank. -/
theorem newtonDeterminantPair_read {q degree : ℕ} (hw : 5 * (degree + 1) < 2 ^ q)
    (a : Fin (degree + 1) → GaussianFraction) (slot : Fin ((degree + 1) * 2)) (bit : Fin (2 ^ q)) :
    let B := newtonDeterminantPair q degree slot.val
    let S := newtonDeterminantSchedule q degree slot.val
    B.contents (gaussianFractionRecordsBits a) B.depth bit.val =
      modularBit ((newtonIntegerMatrix a).cramer (newtonIntegerRightSide a) slot : Word q) bit ∧
    B.contents (gaussianFractionRecordsBits a) B.depth (S.width + bit.val) =
      modularBit ((newtonIntegerMatrix a).det : Word q) bit := by
  intro B S
  let J := fun arm => newtonDeterminantSchedule q degree (newtonPairColumn degree slot.val arm)
  let input := gaussianFractionRecordsBits (q := q) a
  let b : Fin (J 0).width := bit.castLE (newtonDeterminantWord_le_width q degree _)
  have read (k : Fin 2) :
      B.contents input B.depth (k.val * S.width + bit.val) =
        modularBit ((newtonIntegerArm a (newtonPairColumn degree slot.val k.val)).det : Word
          q) bit := by
    have h := broadcastFamily_contents (family := J) (blocks := 2) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) input k b
    have hnext : (J k.val).contents input (J k.val).depth bit.val = _ :=
      newtonDeterminantSchedule_contents hw a (newtonPairColumn degree slot.val k.val) bit
    exact h.trans hnext
  have h₀ := read (0 : Fin 2)
  have h₁ := read (1 : Fin 2)
  have e₀ : (0 : Fin 2).val * S.width + bit.val = bit.val := by
    change 0 * S.width + bit.val = _
    rw [zero_mul, zero_add]
  have e₁ : (1 : Fin 2).val * S.width + bit.val = S.width + bit.val := by
    change 1 * S.width + bit.val = _
    rw [one_mul]
  have c₀ : newtonPairColumn degree slot.val (0 : Fin 2).val = slot.val := rfl
  have c₁ : newtonPairColumn degree slot.val (1 : Fin 2).val = (degree + 1) * 2 := rfl
  rw [e₀, c₀, newtonIntegerArm_det] at h₀
  rw [e₁, c₁, newtonIntegerArm, dite_eq_right (Nat.lt_irrefl _)] at h₁
  exact ⟨h₀, h₁⟩

end RelativizedClasses
