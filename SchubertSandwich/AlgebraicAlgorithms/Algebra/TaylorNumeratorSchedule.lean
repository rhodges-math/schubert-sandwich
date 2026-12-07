import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.TaylorPowerFrame
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.SumTensor

/-! # A modular Taylor numerator from the linear and denominator power arrays -/

namespace RelativizedClasses

open Polynomial Finset
open scoped Polynomial BigOperators

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))
private abbrev Gauss (q : ℕ) := QuadraticAlgebra (Word q) (-1) 0

/-- The fixed count of coefficient indices in each of the two tensor halves. -/
abbrev taylorBankHalf (q : ℕ) : ℕ := 2 ^ (q - 1)

/-- A positive word exponent divides the Taylor bank into two equal halves. -/
theorem taylorBankHalf_double {q : ℕ} (hq : 0 < q) : 2 ^ q = taylorBankHalf q + taylorBankHalf
    q := by
  conv_lhs => rw [show q = q - 1 + 1 by omega]
  rw [pow_succ, Nat.mul_two]

private theorem taylorBankHalf_le (q : ℕ) : taylorBankHalf q ≤ 2 ^ q :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)

private theorem modularBit_negOne {q : ℕ} (bit : Fin (2 ^ q)) :
    modularBit (-1 : Word q) bit = true := by
  have h := modularBit_complement (0 : Word q) bit
  change modularBit (-(0 : Word q) - 1) bit = _ at h
  simpa only [neg_zero, zero_sub, modularBit, ZMod.val_zero, Nat.zero_testBit, Bool.not_false]
    using h

/-- The linear basis is dX+a. -/
noncomputable def taylorLinearBasis {q : ℕ} (d : Word q) (a : Gauss q) : GaussianModPolynomial q :=
  C (algebraMap (Word q) (Gauss q) d) * X + C a

/-- The second basis carries the denominator powers as constant polynomials. -/
noncomputable def taylorDenominatorBasis {q : ℕ} (d : Word q) : GaussianModPolynomial q :=
  C (algebraMap (Word q) (Gauss q) d)

private theorem taylorDenominatorBasis_read {q : ℕ} (d : Word q) (k : ℕ) :
    (((taylorDenominatorBasis d) ^ k).coeff 0).re = d ^ k := by
  rw [taylorDenominatorBasis, ← C_pow, coeff_C_zero, ← map_pow, QuadraticAlgebra.algebraMap_re]

/-- The numerator of a degree-bounded sum of powers with a homogeneous scale. -/
noncomputable def weightedPowerSumMod {q : ℕ} (degree : ℕ) (p : GaussianModPolynomial q)
    (d : Word q) (L : GaussianModPolynomial q) : GaussianModPolynomial q :=
  ∑ j ∈ range (degree + 1),
    C (algebraMap (Word q) (Gauss q) (d ^ (degree - j)) * p.coeff j) * L ^ j

/-- The input factors are obtained by adding one of the packed-word offsets to the
original coefficients or the required basis power. -/
def taylorNumeratorFactorGate (q degree out term factor bit : ℕ) : AddressedGate :=
  let H := taylorBankHalf q
  let j := term % H
  let imag := decide (H ≤ out)
  let second := decide (H ≤ term)
  if factor = 0 then
    .constant (if j ≤ degree then
      if imag = false ∧ second = true then true else decide (bit = 0)
      else false)
  else if factor = 1 then .copy
    ((taylorPowerBank q).width + gaussianCoefficientAddress q second j bit)
  else if factor = 2 then .copy
    (j * gaussianBasisWord q + gaussianCoefficientAddress q (imag != second) (out % H) bit)
  else if factor = 3 then .copy
    ((gaussianPowerBasis q).width + ((degree - j) * gaussianBasisWord q + bit))
  else .constant (decide (bit = 0))

/-- Compute all coefficient words, allocating one tensor row per component and retained index. -/
abbrev taylorNumeratorSchedule (q degree : ℕ) : LayerSchedule :=
  wordProductSums (taylorPowerFrame q) q (wordProductFactorRoute q (taylorNumeratorFactorGate
    q degree))

private noncomputable def taylorNumeratorValues {q : ℕ} (degree : ℕ) (p : GaussianModPolynomial q)
    (d : Word q) (L : GaussianModPolynomial q) (out term factor : ℕ) : Word q :=
  gaussianSumFactor (taylorBankHalf q) degree p.coeff
    (fun j i => (L ^ j).coeff i) (fun j => d ^ (degree - j))
    (decide (taylorBankHalf q ≤ out)) (out % taylorBankHalf q) term factor

private theorem taylorNumeratorFactorGate_eval {q degree : ℕ} (hdeg : degree < taylorBankHalf q)
    (p : GaussianModPolynomial q) (d : Word q) (L : GaussianModPolynomial q) (out term factor bit
      : Fin (2 ^ q)) :
    (taylorNumeratorFactorGate q degree out.val term.val factor.val bit.val).eval
      ((taylorPowerFrame q).contents (taylorPowerInputs L (taylorDenominatorBasis d) p)
        (taylorPowerFrame q).depth) =
      modularBit (taylorNumeratorValues degree p d L out.val term.val factor.val) bit := by
  let H := taylorBankHalf q
  let j : Fin (2 ^ q) := ⟨term.val % H, (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le
    (taylorBankHalf_le _)⟩
  let i : Fin (2 ^ q) := ⟨out.val % H, (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le
    (taylorBankHalf_le _)⟩
  let e : Fin (2 ^ q) := ⟨degree - j.val, ((Nat.sub_le _ _).trans_lt hdeg).trans_le
    (taylorBankHalf_le _)⟩
  let imag := decide (H ≤ out.val)
  let second := decide (H ≤ term.val)
  simp only [taylorNumeratorFactorGate, taylorNumeratorValues, gaussianSumFactor]
  by_cases h₀ : factor.val = 0
  · rw [ite_eq_left h₀, ite_eq_left h₀, AddressedGate.eval]
    by_cases h : j.val ≤ degree
    · rw [ite_eq_left h, ite_eq_left h]
      by_cases hsign : imag = false ∧ second = true
      · rw [ite_eq_left hsign, ite_eq_left hsign, modularBit_negOne]
      · rw [ite_eq_right hsign, ite_eq_right hsign, modularBit_one]
    · rw [ite_eq_right h, ite_eq_right h]
      simp only [modularBit, ZMod.val_zero, Nat.zero_testBit]
  · rw [ite_eq_right h₀, ite_eq_right h₀]
    by_cases h₁ : factor.val = 1
    · rw [ite_eq_left h₁, ite_eq_left h₁, AddressedGate.eval]
      exact taylorPowerFrame_readOriginal _ _ _ second j bit
    · rw [ite_eq_right h₁, ite_eq_right h₁]
      by_cases h₂ : factor.val = 2
      · rw [ite_eq_left h₂, ite_eq_left h₂, AddressedGate.eval]
        have h := taylorPowerFrame_readPower
          L (taylorDenominatorBasis d) p 0 j i bit (imag != second)
        simpa only [Fin.val_zero, zero_mul, zero_add, ite_true] using h
      · rw [ite_eq_right h₂, ite_eq_right h₂]
        by_cases h₃ : factor.val = 3
        · rw [ite_eq_left h₃, ite_eq_left h₃, AddressedGate.eval]
          have h := taylorPowerFrame_readPower L (taylorDenominatorBasis d)
            p 1 e 0 bit false
          simpa only [Fin.val_one, one_mul, one_ne_zero, ite_false, Fin.val_zero,
            gaussianCoefficientAddress, Bool.toNat_false, zero_mul, zero_add,
            PolynomialSystems.QuadraticComponents.component_false, taylorDenominatorBasis_read]
              using h
        · rw [ite_eq_right h₃, ite_eq_right h₃, AddressedGate.eval, modularBit_one]

/-- The chosen register gives the exact coefficient of the homogeneous power sum. -/
theorem taylorNumeratorSchedule_contents {q degree : ℕ} (hq : 2 ≤ q) (hdeg : degree <
    taylorBankHalf q)
    (p : GaussianModPolynomial q) (d : Word q) (L : GaussianModPolynomial q) (imag : Bool)
    (i : Fin (taylorBankHalf q)) (bit : Fin (2 ^ q)) :
    (taylorNumeratorSchedule q degree).contents
      (taylorPowerInputs L (taylorDenominatorBasis d) p)
      (taylorNumeratorSchedule q degree).depth
      ((imag.toNat * taylorBankHalf q + i.val) * (wordSumSchedule q).width + bit.val) =
      modularBit (PolynomialSystems.QuadraticComponents.component imag ((weightedPowerSumMod degree
        p d L).coeff i.val)) bit := by
  let H := taylorBankHalf q
  have hW := taylorBankHalf_double (q := q) (by omega)
  let out : Fin (2 ^ q) := ⟨imag.toNat * H + i.val, by
    rw [hW]
    have hi := i.isLt
    cases imag <;> simp only [Bool.toNat_false, zero_mul, zero_add, Bool.toNat_true,
      one_mul] <;> omega⟩
  have himag : decide (H ≤ out.val) = imag := by
    cases imag
    · have h : out.val = i.val := by change 0 * H + i.val = _; simp only [zero_mul, zero_add]
      rw [h]
      exact decide_eq_false (Nat.not_le_of_gt i.isLt)
    · have h : out.val = H + i.val := by change 1 * H + i.val = _; rw [one_mul]
      rw [h]
      exact decide_eq_true (Nat.le_add_right _ _)
  have hi : out.val % H = i.val := by
    change (imag.toNat * H + i.val) % H = i.val
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  have hfour : 4 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) hq
  have run := wordProductSums_routedContents (source := taylorPowerFrame q)
    (factor := taylorNumeratorFactorGate q degree)
    (input := taylorPowerInputs L (taylorDenominatorBasis d) p)
    (values := taylorNumeratorValues degree p d L)
    (taylorNumeratorFactorGate_eval hdeg p d L) out bit
  change (taylorNumeratorSchedule q degree).contents _ _ (out.val * (wordSumSchedule q).width
    + bit.val) = _
  refine run.trans ?_
  congr 1
  simp only [taylorNumeratorValues]
  rw [sum_gaussianSumFactor hW hfour (Nat.succ_le_of_lt hdeg)]
  rw [show decide (taylorBankHalf q ≤ out.val) = imag from himag,
    show out.val % taylorBankHalf q = i.val from hi, weightedPowerSumMod, finsetSum_coeff]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_C_mul, mul_assoc]

end RelativizedClasses
