import SchubertSandwich.AlgebraicAlgorithms.Algebra.TaylorNumeratorSchedule

/-! # The compact directory for the homogeneous Taylor coefficient array -/

namespace RelativizedClasses

open Complexity

private theorem gaussianCoefficientDirectory {w : List Bool → ℕ} (hw : DirectoryNat w)
    {imag : List Bool → Prop} [DecidablePred imag] (hi : FPPred imag)
    {coefficient bit : List Bool → ℕ} (hc : DirectoryNat coefficient) (hb : DirectoryNat bit) :
    DirectoryNat (fun x =>
      (decide (imag x)).toNat * (w x * w x) + (coefficient x * w x + bit x)) := by
  let front := DirectoryNat.branch hi (hw.mul hw) (DirectoryNat.constant 0)
  refine mem_FP_of_eq (front.add ((hc.mul hw).add hb)) (fun x => congrArg Nat.bits ?_)
  by_cases h : imag x <;> simp [h]

private theorem taylorNumeratorFactorDirectory {q degree : List Bool → ℕ}
    (hq : UnaryFn q) (hd : DirectoryNat degree)
    {shape : List Bool → List Bool} {out term factor bit : List Bool → ℕ}
    (hs : shape ∈ FP) (ho : DirectoryNat out) (ht : DirectoryNat term)
    (hf : DirectoryNat factor) (hb : DirectoryNat bit) :
    DirectoryGate (fun x => taylorNumeratorFactorGate (q (shape x)) (degree (shape x))
      (out x) (term x) (factor x) (bit x)) := by
  let q' := hq.comp hs
  let half := DirectoryNat.twoPow (q'.sub (UnaryFn.const 1))
  let n := DirectoryNat.twoPow q'
  let d := hd.comp hs
  let j := ht.mod half
  let imag := half.le ho
  let second := half.le ht
  let crossed := (imag.and second.not).or (imag.not.and second)
  let W := (gaussianPowerBasisDirectory q').width
  let B := ((gaussianPowerBasisDirectory q').replicate (DirectoryNat.constant 2)).width
  let word := (gaussianPolynomialPowerDirectory q' q' (DirectoryNat.constant 0)).width
  let original := B.add (gaussianCoefficientDirectory n second j hb)
  let numerator := (j.mul word).add (gaussianCoefficientDirectory n crossed (ho.mod half) hb)
  let denominator := W.add (((d.sub j).mul word).add hb)
  let low := DirectoryGate.test (hb.eq (DirectoryNat.constant 0))
  have h := DirectoryGate.branch (hf.eq (DirectoryNat.constant 0)) (.branch (j.le d)
      (.branch (imag.not.and second) (DirectoryGate.constant true) low) (DirectoryGate.constant
        false))
    (.branch (hf.eq (DirectoryNat.constant 1)) (.copy original)
      (.branch (hf.eq (DirectoryNat.constant 2)) (.copy numerator)
        (.branch (hf.eq (DirectoryNat.constant 3)) (.copy denominator) low)))
  apply h.equal
  intro x
  let i := 2 ^ (q (shape x) - 1) ≤ out x
  let j := 2 ^ (q (shape x) - 1) ≤ term x
  let _ : Decidable i := Nat.decLe _ _
  let _ : Decidable j := Nat.decLe _ _
  have hx : decide ((i ∧ ¬j) ∨ (¬i ∧ j)) = (decide i != decide j) := by
    by_cases hi : i <;> by_cases hj : j <;> simp [hi, hj]
  have hsign : (¬i ∧ j) ↔ (decide i = false ∧ decide j = true) := by simp
  have hc : (if ¬i ∧ j then AddressedGate.constant true else .constant (decide (bit x = 0))) =
      .constant (if decide i = false ∧ decide j = true then true else decide (bit x = 0)) := by
    by_cases h : ¬i ∧ j
    · rw [ite_eq_left h, ite_eq_left (hsign.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun he => h (hsign.mpr he))]
  simp only [taylorNumeratorFactorGate, gaussianCoefficientAddress]
  have he : (if term x % taylorBankHalf (q (shape x)) ≤ degree (shape x) then
      AddressedGate.constant (if decide i = false ∧ decide j = true then true else decide
        (bit x = 0))
      else AddressedGate.constant false) =
    .constant (if term x % taylorBankHalf (q (shape x)) ≤ degree (shape x) then
      if decide i = false ∧ decide j = true then true else decide (bit x = 0) else false) := by
    split <;> rfl
  change (if factor x = 0 then _ else _) = _
  rw [show decide ((i ∧ ¬j) ∨ (¬i ∧ j)) = (decide i != decide j) from hx, hc, he]

/-- The Taylor coefficient tensor routing uses only a fixed number of operations
on the shape and register address. -/
theorem taylorNumeratorDirectory {q degree : List Bool → ℕ}
    (hq : UnaryFn q) (hd : DirectoryNat degree) :
    LayerDirectory (fun x => taylorNumeratorSchedule (q x) (degree x)) := by
  apply wordProductSumsDirectory (taylorPowerFrameDirectory hq) hq
  apply wordProductFactorDirectory hq (factor := fun shape => taylorNumeratorFactorGate (q shape)
    (degree shape))
  intro shape out term factor bit hs ho ht hf hb
  exact taylorNumeratorFactorDirectory hq hd hs ho ht hf hb

end RelativizedClasses
