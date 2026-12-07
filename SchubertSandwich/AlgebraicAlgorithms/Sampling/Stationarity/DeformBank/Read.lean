import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.DeformBank.Correct
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.DeformBank.Polynomial
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.MomentConstraintWords
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.BitTests

/-! # The coefficient bank of the inner stationarity deformation -/

namespace RelativizedClasses

open PolynomialSystems Complexity

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The full row prefix agrees with the exact flattened feasibility line. -/
theorem stationarityDeformationBank_prefix {source : LayerSchedule} {q rows n radix : ℕ}
    {active : ℕ → Bool} {moment : ℕ → ℕ → ℕ → AddressedGate}
    (hb : 1 < radix) (input : Fin source.literalCount → Bool)
    (p r : ℕ → MvPolynomial (Fin n) ℤ)
    (hp : ∀ (row : Fin rows) (slot bit : Fin (2 ^ q)),
      source.contents input source.depth ((row.val * 2 ^ q + slot.val) * 2 ^ q + bit.val) =
        modularBit ((radixPolynomial radix (p row.val)).coeff slot.val : Word q) bit)
    (hr : ∀ (row : Fin rows) (slot bit : Fin (2 ^ q)),
      (moment row.val slot.val bit.val).eval (source.contents input source.depth) =
        modularBit ((radixPolynomial radix (r row.val)).coeff slot.val : Word q) bit)
    (hDegree : ∀ row : Fin rows, max (p row.val).totalDegree (r row.val).totalDegree + 1 < radix)
    (row : Fin rows) (slot bit : Fin (2 ^ q)) :
    let bank := stationarityDeformationBank source q rows radix active moment
    bank.contents input bank.depth ((row.val * 2 ^ q + slot.val) * 2 ^ q + bit.val) =
      if active row.val then polynomialPrefixBits
        (radixWordPolynomial (q := q) radix (flatPolynomialLine (p row.val) (r row.val)))
        (polynomialPrefixAddress slot bit)
      else false := by
  intro bank
  have hd := hDegree row
  have hp' : (p row.val).totalDegree < radix :=
    (le_max_left _ _).trans_lt ((Nat.le_succ _).trans_lt hd)
  have hr' : (r row.val).totalDegree < radix :=
    (le_max_right _ _).trans_lt ((Nat.le_succ _).trans_lt hd)
  have hLine := (flatPolynomialLine_degree_le (p row.val) (r row.val)).trans_lt hd
  change (stationarityDeformationBank source q rows radix active moment).contents _ _ _ = _
  rw [stationarityDeformationBank_contents input
    (fun row slot => ((radixPolynomial radix (p row)).coeff slot : Word q))
    (fun row slot => ((radixPolynomial radix (r row)).coeff slot : Word q)) hp hr row slot]
  by_cases ha : active row.val = true
  · rw [ite_eq_left ha, ite_eq_left ha, polynomialPrefixBits_at, Polynomial.coeff_map,
      radixPolynomial_flatPolynomialLine_coeff hb _ _ hp' hr' hLine]
    by_cases h0 : slot.val % radix = 0
    · simp [h0]
    · by_cases h1 : slot.val % radix = 1 <;> simp [h0, h1, modularBit]
  · rw [ite_eq_right ha, ite_eq_right ha]

/-- Route one moment coefficient as a literal calculated from its row and spatial slot. -/
def stationarityMomentRoute (n radix degree : ℕ) (values : ℕ → ℕ)
    (row slot bit : ℕ) : AddressedGate :=
  .constant ((diagonalMomentWord n radix degree (values row) slot).testBit bit)

/-- The moment route supplies the exact coefficient of the diagonal constraint. -/
theorem stationarityMomentRoute_eval {q n radix degree : ℕ} (values : ℕ → ℕ)
    (row slot : ℕ) (bit : Fin (2 ^ q)) (read : ℕ → Bool) :
    (stationarityMomentRoute n radix degree values row slot bit.val).eval read =
      modularBit ((radixPolynomial radix (diagonalMomentConstraint degree (values row : ℤ) :
        MvPolynomial (Fin n) ℤ)).coeff slot : Word q) bit := by
  rw [stationarityMomentRoute, AddressedGate.eval, diagonalMomentWord_coeff,
    Int.cast_natCast, modularBit_natCast]

/-- Each bit of the moment row has a compact literal description. -/
theorem stationarityMomentRoute_directory {n radix degree A : List Bool → ℕ}
    {values : List Bool → ℕ → ℕ} (hn : UnaryFn n) (hb : DirectoryNat radix)
    (hd : DirectoryNat degree) (hA : UnaryFn A)
    (hValues : ∀ {shape : List Bool → List Bool} {row : List Bool → ℕ}, shape ∈ FP →
      DirectoryNat row → DirectoryNat (fun x => values (shape x) (row x)))
    (hBound : ∀ x row, values x row ≤ 2 ^ A x)
    {shape : List Bool → List Bool} {row slot bit : List Bool → ℕ} (hp : shape ∈ FP)
    (hr : DirectoryNat row) (hs : DirectoryNat slot) (hi : DirectoryNat bit) :
    DirectoryGate (fun x => stationarityMomentRoute (n (shape x)) (radix (shape x))
      (degree (shape x)) (values (shape x)) (row x) (slot x) (bit x)) := by
  apply DirectoryGate.literal
  exact (diagonalMomentWord_directory (hn.comp hp) (hb.comp hp) (hd.comp hp) (hValues hp hr)
    hs (hA.comp hp) (fun x => hBound (shape x) (row x))).testBit hi

end RelativizedClasses
