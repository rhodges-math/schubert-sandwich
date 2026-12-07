import SchubertSandwich.Paper.ConditionalShiftLocateArithmetic
import SchubertSandwich.Encodings.WordWidths
import SchubertSandwich.LinearProgramming.Words.Bounds

/-! # Polynomial-time exact location and margin tests on rational words -/

namespace Sandwich

open Complexity LinearProgramming

/-- One signed width covers both rational division inputs and all face comparisons. -/
def shiftedLocateWidth (width p s : ℕ) : ℕ :=
  2 * width + 2 * p + 5 * s + 16

private theorem abs_le_wordPower {W : ℕ} {a : ℤ} (ha : Fits W a) : |a| ≤ 2 ^ W :=
  ha.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))

private theorem abs_twoPower (s : ℕ) : |(2 : ℤ) ^ s| ≤ 2 ^ s := by
  rw [abs_of_nonneg (by positivity)]

private theorem abs_div_le_abs (a b : ℤ) : |a / b| ≤ |a| := by
  have h : ((a / b).natAbs : ℤ) ≤ (a.natAbs : ℤ) := by
    exact_mod_cast Int.natAbs_ediv_le_natAbs a b
  simpa only [Int.natCast_natAbs] using h

private theorem euclideanQuotient_wordFn {W : List Bool → ℕ} {A B : List Bool → ℤ}
    (ha : WordFn W A) (hb : WordFn W B) (haf : ∀ z, Fits (W z) (A z))
    (hbf : ∀ z, Fits (W z) (B z)) (hpos : ∀ z, 0 < B z) :
    WordFn W fun z => A z / B z := by
  have ht := ha.tdiv hb haf hbf (fun z => (hpos z).ne')
  have hr := ha.tmod hb haf hbf (fun z => (hpos z).ne')
  refine (WordFn.ite (FPPred.neg_of_wordFn hr (fun z => fits_tmod (haf z)))
    (ht.sub (WordFn.const ha.width 1)) ht).of_eq fun z => ?_
  rw [Int.ediv_eq_tdiv, Int.sign_eq_one_of_pos (hpos z)]
  by_cases nonneg : 0 ≤ A z ∨ B z ∣ A z
  · have htmod : 0 ≤ (A z).tmod (B z) := by
      rw [Int.tmod_eq_emod, ite_eq_left nonneg, Nat.cast_zero, sub_zero]
      exact Int.emod_nonneg _ (hpos z).ne'
    rw [ite_eq_right (not_lt_of_ge htmod), ite_eq_left nonneg, sub_zero]
  · have htmod : (A z).tmod (B z) < 0 := by
      rw [Int.tmod_eq_emod, ite_eq_right nonneg, Int.natCast_natAbs, abs_of_pos (hpos z)]
      exact sub_neg.mpr (Int.emod_lt_of_pos _ (hpos z))
    rw [ite_eq_left htmod, ite_eq_right nonneg]

/-- From fitting signed rational data and unary exponents, compute the signed and normalized
interval indices and both strict-margin and retained-radial predicates at a common width. -/
theorem shiftedLocate_words {V P S K : List Bool → ℕ} {N D : List Bool → ℤ}
    (hN : WordFn V N) (hD : WordFn V D) (hp : UnaryFn P) (hs : UnaryFn S) (hk : UnaryFn K)
    (hNfit : ∀ z, Fits (V z) (N z)) (hDfit : ∀ z, Fits (V z) (D z))
    (hDpos : ∀ z, 0 < D z) (hK : ∀ z, K z < 2 ^ S z) {q : ℕ} (hq : q ≤ 16) :
    let W := fun z => shiftedLocateWidth (V z) (P z) (S z)
    let J := fun z => shiftedLocateIndex (P z) (S z) (K z) (N z) (D z)
    WordFn W J ∧ WordFn W (fun z => ((shiftedIndexMod (P z) (J z)).val : ℤ)) ∧
      FPPred (fun z => shiftedLocateMargin q (P z) (S z) (K z) (N z) (D z)) ∧
      FPPred (fun z => shiftedLocatedRadialFits (P z) (S z) (K z) (J z)) := by
  intro W J
  let A z := shiftedLocateNumerator (P z) (S z) (K z) (N z) (D z)
  let B z := shiftedLocateDenominator (S z) (D z)
  let R z := shiftedLocateRemainder (P z) (S z) (K z) (N z) (D z)
  let M z : ℤ := 2 ^ S z
  have hW : UnaryFn W :=
    ((((UnaryFn.const 2).mul hN.width).add ((UnaryFn.const 2).mul hp)).add
      ((UnaryFn.const 5).mul hs)).add (UnaryFn.const 16)
  have widen : ∀ z, V z ≤ W z := fun z => by dsimp [W, shiftedLocateWidth]; omega
  have hwN := hN.widen hW widen hNfit
  have hwD := hD.widen hW widen hDfit
  have hwK := WordFn.ofNat hW hk
  have hwA : WordFn W A := (hwN.mul_pow (hp.add hs)).sub (hwK.mul hwD)
  have hwB : WordFn W B := hwD.mul_pow hs
  have hwM : WordFn W M := (WordFn.const hW 2).pow hs
  have hbpos (z : List Bool) : 0 < B z := by
    unfold B shiftedLocateDenominator
    exact mul_pos (hDpos z) (by positivity)
  have kBound (z : List Bool) : |(K z : ℤ)| ≤ (2 : ℤ) ^ S z := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (hK z).le
  have aBound (z : List Bool) : |A z| ≤ (2 : ℤ) ^ (2 * V z + P z + 2 * S z + 1) := by
    have h₁ := abs_mul_le_two_pow (abs_le_wordPower (hNfit z)) (abs_twoPower (P z + S z))
    have h₂ := abs_mul_le_two_pow (kBound z) (abs_le_wordPower (hDfit z))
    simpa only [A, shiftedLocateNumerator, show
      V z + (P z + S z) + (S z + V z) + 1 = 2 * V z + P z + 2 * S z + 1 by omega]
      using abs_sub_le_two_pow h₁ h₂
  have bBound (z : List Bool) : |B z| ≤ (2 : ℤ) ^ (V z + S z) :=
    abs_mul_le_two_pow (abs_le_wordPower (hDfit z)) (abs_twoPower (S z))
  have aFit (z : List Bool) : Fits (W z) (A z) :=
    fits_of_abs_le_two_pow (aBound z) (by dsimp [W, shiftedLocateWidth]; omega)
  have bFit (z : List Bool) : Fits (W z) (B z) :=
    fits_of_abs_le_two_pow (bBound z) (by dsimp [W, shiftedLocateWidth]; omega)
  have hwJ : WordFn W J := euclideanQuotient_wordFn hwA hwB aFit bFit hbpos
  have jBound (z : List Bool) : |J z| ≤ (2 : ℤ) ^ (2 * V z + P z + 2 * S z + 1) :=
    (abs_div_le_abs (A z) (B z)).trans (aBound z)
  have jFit (z : List Bool) : Fits (W z) (J z) :=
    fits_of_abs_le_two_pow (jBound z) (by dsimp [W, shiftedLocateWidth]; omega)
  have hwPeriod := (WordFn.const hW 2).pow hp
  have hwMod := hwJ.emod_of_pos hwPeriod jFit
    (fun z => fits_of_abs_le_two_pow (abs_twoPower (P z)) (by
      dsimp [W, shiftedLocateWidth]
      omega)) (fun _ => by positivity)
  have hwNormalized : WordFn W (fun z => ((shiftedIndexMod (P z) (J z)).val : ℤ)) :=
    hwMod.of_eq fun z => by
      change J z % 2 ^ P z = (((J z % 2 ^ P z).toNat : ℕ) : ℤ)
      exact (Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))).symm
  refine ⟨hwJ, hwNormalized, ?_, ?_⟩
  · have hwR : WordFn W R := hwA.emod_of_pos hwB aFit bFit hbpos
    have rNonneg (z : List Bool) : 0 ≤ R z := Int.emod_nonneg _ (hbpos z).ne'
    have rLe (z : List Bool) : R z ≤ B z := (Int.emod_lt_of_pos (A z) (hbpos z)).le
    have rBound (z : List Bool) : |R z| ≤ (2 : ℤ) ^ (V z + S z) := by
      rw [abs_of_nonneg (rNonneg z)]
      exact (rLe z).trans (by simpa only [abs_of_pos (hbpos z)] using bBound z)
    have brBound (z : List Bool) : |B z - R z| ≤ (2 : ℤ) ^ (V z + S z) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (rLe z))]
      exact (sub_le_self _ (rNonneg z)).trans
        (by simpa only [abs_of_pos (hbpos z)] using bBound z)
    have qBound : |(q : ℤ)| ≤ (2 : ℤ) ^ 4 := by
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      exact_mod_cast hq
    have h16 : |(16 : ℤ)| ≤ (2 : ℤ) ^ 4 := by norm_num
    have scaled (z : List Bool) := abs_mul_le_two_pow h16 (abs_twoPower (S z))
    have qB (z : List Bool) := abs_mul_le_two_pow qBound (bBound z)
    have hqB := (WordFn.const hW (q : ℤ)).mul hwB
    have hsM := (WordFn.const hW 16).mul hwM
    exact (FPPred.lt_of_wordFn hqB (hsM.mul hwR) fun z =>
      fits_of_abs_le_two_pow (abs_sub_le_two_pow (qB z)
        (abs_mul_le_two_pow (scaled z) (rBound z))) (by
          dsimp [W, shiftedLocateWidth]
          omega)).and
        (FPPred.lt_of_wordFn hqB (hsM.mul (hwB.sub hwR)) fun z =>
          fits_of_abs_le_two_pow (abs_sub_le_two_pow (qB z)
            (abs_mul_le_two_pow (scaled z) (brBound z))) (by
              dsimp [W, shiftedLocateWidth]
              omega))
  · have hnonneg := (FPPred.neg_of_wordFn hwJ jFit).not.of_iff fun _ => not_lt
    have hleft := ((hwJ.add (WordFn.const hW 1)).mul hwM).add hwK
    have hright := (WordFn.const hW 2).pow (hp.add hs)
    have hdiff (z : List Bool) :
        Fits (W z) ((J z + 1) * M z + (K z : ℤ) - (2 : ℤ) ^ (P z + S z)) := by
      have hj := abs_add_le_two_pow (jBound z) (by norm_num : |(1 : ℤ)| ≤ 2 ^ 0)
      have hl := abs_add_le_two_pow (abs_mul_le_two_pow hj (abs_twoPower (S z))) (kBound z)
      apply fits_of_abs_le_two_pow (abs_sub_le_two_pow hl (abs_twoPower (P z + S z)))
      dsimp [W, shiftedLocateWidth]
      omega
    exact hnonneg.and (FPPred.le_of_wordFn hleft hright hdiff)

end Sandwich
