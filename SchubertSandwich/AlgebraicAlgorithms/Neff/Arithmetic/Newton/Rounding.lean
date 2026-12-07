import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Newton.DeterminantPair
import SchubertSandwich.AlgebraicAlgorithms.Algebra.DyadicFloorSchedule
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.DivisionDirectory
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.MagnitudeDirectory

/-! # Exact dyadic Newton coefficients from the addressed determinant pair -/

namespace PolynomialSystems

open Matrix

private theorem newtonDeterminantBound {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, |A i j| ≤ (2 : ℤ) ^ cap) : |A.det| ≤ (2 : ℤ) ^ ((n + cap) * n) := by
  have hn : (n : ℤ) ≤ (2 : ℤ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
  refine (LinearProgramming.abs_int_det_le_pow A _ (by positivity) hA).trans ?_
  rw [pow_mul (2 : ℤ) (n + cap) n, pow_add (2 : ℤ) n cap]
  have hm : 0 ≤ (2 : ℤ) ^ cap := by positivity
  exact pow_le_pow_left₀ (mul_nonneg (by positivity) hm) (mul_le_mul_of_nonneg_right hn hm) n

/-- The unsigned determinant is positive and fits the uniform Newton envelope. -/
theorem newtonIntegerMatrix_det_bound {degree cap : ℕ} {a : Fin (degree + 1) → GaussianFraction}
    (h : ∀ j, (a j).Fits cap) :
    (newtonIntegerMatrix a).det.toNat ≤ 2 ^ newtonIntegerDeterminantBits degree cap := by
  have hp := newtonIntegerMatrix_det_pos a
  have hB := newtonDeterminantBound (newtonIntegerMatrix a) (newtonIntegerMatrix_abs h)
  rw [abs_of_nonneg hp.le] at hB
  have hk : (newtonIntegerMatrix a).det = ((newtonIntegerMatrix a).det.toNat : ℤ) :=
    (Int.toNat_of_nonneg hp.le).symm
  rw [hk] at hB
  exact_mod_cast hB

/-- A Cramer numerator obeys the same envelope after changing either sign. -/
theorem newtonIntegerCramer_signed_bound {degree cap : ℕ} {a : Fin (degree + 1) → GaussianFraction}
    (h : ∀ j, (a j).Fits cap) (col : Fin ((degree + 1) * 2)) (negative : Bool) :
    |(((if negative then -1 else 1) *
        (newtonIntegerMatrix a).cramer (newtonIntegerRightSide a) col : ℤ) : ℝ)| ≤
      (2 : ℝ) ^ newtonIntegerDeterminantBits degree cap := by
  have hB := newtonDeterminantBound
    ((newtonIntegerMatrix a).updateCol col (newtonIntegerRightSide a))
      (newtonIntegerCramerMatrix_abs h col)
  rw [← Matrix.cramer_apply] at hB
  have hr : |((newtonIntegerMatrix a).cramer (newtonIntegerRightSide a) col : ℝ)| ≤
      (2 : ℝ) ^ newtonIntegerDeterminantBits degree cap := by exact_mod_cast hB
  cases negative <;> simpa using hr

end PolynomialSystems

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial Matrix
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Read the numerator, negate it when prescribed by the reversed coefficient
order, and retain the common determinant. -/
abbrev newtonSignedPair (q degree k : ℕ) : LayerSchedule :=
  let slot := 2 * (degree - k)
  let B := newtonDeterminantPair q degree slot
  let N := signedNegationFrame q
  let w := (newtonDeterminantSchedule q degree slot).width
  B.routeInto (N.carryAlong (2 ^ q)) (N.carryRoute AddressedGate.copy (fun j => .copy (w + j)))

/-- The two relevant word banks are exposed directly to the rounded divider. -/
def newtonRoundingOperand (q degree k i : ℕ) : AddressedGate :=
  let n := 2 ^ q
  if i < n then
    if (degree - k) % 2 = 0 then .copy ((wordSubtractSchedule q).width + i) else .copy i
  else .copy ((signedNegationFrame q).width + (i - n))

/-- The output word is the floor of a Newton coefficient at the specified scale. -/
abbrev newtonRoundedCoefficientSchedule (q degree k width precision : ℕ) : LayerSchedule :=
  (newtonSignedPair q degree k).routeInto (scaledFloorSchedule q width precision)
    (newtonRoundingOperand q degree k)

/-- Every phase has a compact descriptor, including the signed coefficient selection. -/
theorem newtonRoundedCoefficientDirectory {q degree k width precision : List Bool → ℕ}
    (hq : UnaryFn q) (hd : DirectoryNat degree) (hk : DirectoryNat k)
    (hw : DirectoryNat width) (hp : DirectoryNat precision) :
    LayerDirectory (fun x => newtonRoundedCoefficientSchedule (q x) (degree x) (k x) (width x)
      (precision x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let j := hd.sub hk
  let ix := (c 2).mul j
  let B := newtonDeterminantPairDirectory hq hd ix
  let S := newtonDeterminantDirectory hq hd ix
  let N := signedNegationDirectory hq
  have D : LayerDirectory (fun x => newtonSignedPair (q x) (degree x) (k x)) := by
    apply B.routeCarryAlong N n
    · intro shape layer wire hf _ hi
      exact DirectoryGate.copy hi
    · intro shape layer wire hf _ hi
      exact .copy ((S.width.comp hf).add hi)
  apply D.routeInto (scaledFloorDirectory hq hw hp)
  intro shape layer wire hf _ hi
  let w := n.comp hf
  let L := (PolynomialSystems.Berkowitz.wordSubtractDirectory hq).width.comp hf
  let R := N.width.comp hf
  let odd := ((j.comp hf).mod (c 2)).eq (c 0)
  exact .branch (hi.lt w) (.branch odd (.copy (L.add hi)) (.copy hi)) (.copy (R.add (hi.sub w)))

private theorem newtonSignedPair_read {q degree k : ℕ}
    (hw : 5 * (degree + 1) < 2 ^ q) (a : Fin (degree + 1) → GaussianFraction) (bit : Fin (2 ^ q)) :
    let i : Fin (degree + 1) := ⟨degree - k, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
    let j := finProdFinEquiv (i, (0 : Fin 2))
    let M := newtonIntegerMatrix a
    let u := M.cramer (newtonIntegerRightSide a) j
    let D := newtonSignedPair q degree k
    (D.contents (gaussianFractionRecordsBits a) D.depth bit.val =
      modularBit (-(u : Word q)) bit) ∧
    (D.contents (gaussianFractionRecordsBits a) D.depth ((wordSubtractSchedule q).width + bit.val) =
      modularBit (u : Word q) bit) ∧
    (D.contents (gaussianFractionRecordsBits a) D.depth ((signedNegationFrame q).width + bit.val) =
      modularBit (M.det : Word q) bit) := by
  intro i j M u D
  let N := signedNegationFrame q
  let B := newtonDeterminantPair q degree j.val
  let S := newtonDeterminantSchedule q degree j.val
  let input := gaussianFractionRecordsBits (q := q) a
  have ej : j.val = 2 * (degree - k) := by
    change 0 + 2 * (degree - k) = _
    omega
  have eq : D.contents input D.depth =
    (N.carryAlong (2 ^ q)).contents
      (N.carryInputs (modularBit (u : Word q)) (modularBit (M.det : Word q))) N.depth := by
    have h := B.routeCarryAlong_contents N (2 ^ q) AddressedGate.copy (fun j => .copy
      (S.width + j)) input
    have h₁ : (fun bit : Fin N.literalCount => (AddressedGate.copy bit.val).eval (B.contents
      input B.depth)) =
        modularBit (u : Word q) :=
      funext (fun bit => (newtonDeterminantPair_read hw a j bit).1)
    have h₂ : (fun bit : Fin (2 ^ q) => (AddressedGate.copy (S.width + bit.val)).eval
        (B.contents input B.depth)) = modularBit (M.det : Word q) :=
      funext (fun bit => (newtonDeterminantPair_read hw a j bit).2)
    rw [h₁, h₂] at h
    let result (slot : ℕ) : ℕ → Bool :=
      let B' := newtonDeterminantPair q degree slot
      let S' := newtonDeterminantSchedule q degree slot
      let A := B'.routeInto (N.carryAlong (2 ^ q))
        (N.carryRoute AddressedGate.copy (fun j => .copy (S'.width + j)))
      A.contents input A.depth
    change result j.val = _ at h
    change result (2 * (degree - k)) = _
    rw [← ej]
    exact h
  rw [eq]
  have hw' : (wordSubtractSchedule q).width + 2 ^ q ≤ N.width := le_max_right _ _
  have r₁ : bit.val < N.width := bit.isLt.trans_le ((wordSubtractSchedule q).resultCount_le.trans
    ((Nat.le_add_right _ _).trans hw'))
  have r₂ : (wordSubtractSchedule q).width + bit.val < N.width :=
    (Nat.add_lt_add_left bit.isLt _).trans_le hw'
  obtain ⟨e₁, e₂⟩ := signedNegationFrame_contents (u : Word q) bit
  constructor
  · exact (N.carryAlong_core _ _ r₁).trans e₁
  · exact ⟨(N.carryAlong_core _ _ r₂).trans e₂, N.carryAlong_retained _ _ le_rfl bit⟩

/-- The addressed Newton procedure gives the exact dyadic floor of each non-leading coefficient. -/
theorem newtonRoundedCoefficientSchedule_eval {q degree k width precision cap : ℕ} (hk : k < degree)
    (hbank : 5 * (degree + 1) < 2 ^ q)
    (hdivide : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q)
    (hwidth : newtonIntegerDeterminantBits degree cap + precision ≤ width)
    (a : Fin (degree + 1) → GaussianFraction) (ha : ∀ j, (a j).Fits cap) (bit : Fin (2 ^ q)) :
    let P := rationalNeffFactor degree (gaussianMomentStream a)
    let t := ⌊(2 : ℚ) ^ precision * P.coeff k⌋
    (newtonRoundedCoefficientSchedule q degree k width precision).circuit.eval
      (gaussianFractionRecordsBits a) bit = modularBit (t : Word q) bit := by
  intro P t
  let D := newtonSignedPair q degree k
  let Z := scaledFloorSchedule q width precision
  let i : Fin (degree + 1) := ⟨degree - k, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
  let j := finProdFinEquiv (i, (0 : Fin 2))
  let M := newtonIntegerMatrix a
  let u := M.cramer (newtonIntegerRightSide a) j
  let negative := decide ((degree - k) % 2 ≠ 0)
  let num : ℤ := (if negative then -1 else 1) * u
  let den := M.det.toNat
  let source := gaussianFractionRecordsBits (q := q) a
  have he : (-1 : ℤ) ^ (degree - k) = if negative then -1 else 1 := by
    rw [neg_one_pow_eq_ite]
    by_cases h : (degree - k) % 2 = 0
    · simp [negative, Nat.even_iff, h]
    · simp [negative, Nat.even_iff, h]
  have hdet : 0 < M.det := newtonIntegerMatrix_det_pos a
  have hden : 0 < den := by dsimp only [den]; omega
  have hdenCast : (den : ℤ) = M.det := Int.toNat_of_nonneg (newtonIntegerMatrix_det_pos a).le
  have hDB : den ≤ 2 ^ width := (newtonIntegerMatrix_det_bound ha).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hNB := (newtonIntegerCramer_signed_bound ha j negative).trans
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by omega : newtonIntegerDeterminantBits degree cap ≤ width - precision))
  have load : (fun w : Fin Z.literalCount => (newtonRoundingOperand q degree k w.val).eval
      (D.contents source D.depth)) =
      carryInputs (modularBit (num : Word q)) (modularBit (den : Word q)) := by
    funext w
    unfold newtonRoundingOperand carryInputs
    by_cases h : w.val < 2 ^ q
    · rw [ite_eq_left h, dite_eq_left h]
      let bit : Fin (2 ^ q) := ⟨w.val, h⟩
      obtain ⟨hneg, hpos, _⟩ := newtonSignedPair_read (k := k) hbank a bit
      by_cases hsign : (degree - k) % 2 = 0
      · rw [ite_eq_left hsign, AddressedGate.eval]
        have e : num = u := by simp [num, negative, hsign]
        rw [e]
        exact hpos
      · rw [ite_eq_right hsign, AddressedGate.eval]
        have e : num = -u := by simp [num, negative, hsign]
        rw [e, Int.cast_neg]
        exact hneg
    · rw [ite_eq_right h, dite_eq_right h, AddressedGate.eval]
      let bit : Fin (2 ^ q) := ⟨w.val - 2 ^ q, by
        have hh : w.val < 2 * 2 ^ q := w.isLt
        omega⟩
      have hd := (newtonSignedPair_read (k := k) hbank a bit).2.2
      change D.contents source D.depth ((signedNegationFrame q).width + bit.val) =
        modularBit (M.det : Word q) bit at hd
      rw [← hdenCast, Int.cast_natCast] at hd
      exact hd
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change Z.contents _ Z.depth bit.val = _
  rw [load, ← Z.eval_eq_contents]
  have eval := scaledFloorSchedule_eval hdivide num den hden hDB hNB (by omega) bit
  rw [eval]
  congr 1
  have hg := roundRationalNeffFactor_cramer hk a precision
  change (roundPolynomialDyadic P precision).coeff k =
    ((2 ^ precision * ((-1 : ℤ) ^ (degree - k) * u) / M.det : ℤ) : ℚ) / (2 : ℚ) ^ precision at hg
  rw [he, ← hdenCast, roundPolynomialDyadic_coeff] at hg
  simp only [rationalDyadicFloor] at hg
  have hx : ⌊(2 : ℚ) ^ precision * P.coeff k⌋ = (2 ^ precision * num / den : ℤ) := by
    have hpow : (2 : ℚ) ^ precision ≠ 0 := by positivity
    have eq := congrArg (fun v : ℚ => v * (2 : ℚ) ^ precision) hg
    simp only [div_mul_cancel₀ _ hpow] at eq
    rw [mul_comm ((2 : ℚ) ^ precision) (P.coeff k)]
    exact Int.cast_injective eq
  rw [GaussianFraction.floor_scaled, ← hx]

end RelativizedClasses