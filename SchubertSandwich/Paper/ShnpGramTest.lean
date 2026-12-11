import SchubertSandwich.LinearProgramming.Matrix.BareissFP
import SchubertSandwich.LinearProgramming.Matrix.SylvesterCriterion

/-! # The least-singular-value test by exact integer minors

For a rational matrix `M = A / D` with integer numerators `A` and a radius `c = 2⁻ˢ`, the matrix
`Mᵀ M - c² I` is a positive multiple of the integer matrix
`H = 4ˢ Aᵀ A - D² I` (`Sandwich.shnpGram`). By Sylvester's criterion, some Euclidean unit
vector `e` has `‖M e‖ ≤ c` exactly when some leading principal minor of `H` is not positive
(`Sandwich.exists_small_image_iff_not_gramPositive`).

The leading principal minors are read from the diagonal of fraction-free elimination: after
`k` steps the diagonal entry `(k, k)` is the minor of order `k + 1`, provided the earlier minors
are nonzero. The test `Sandwich.BareissPositive` runs the elimination for `k` steps for each `k`
and checks that this entry is positive. It accepts exactly when all leading minors are positive
(`Sandwich.bareissPositive_iff`), and it is polynomial-time (`Sandwich.bareissPositive_fpPred`).
-/

namespace Sandwich

open Complexity LinearProgramming Matrix

/-- The integer matrix `4ˢ Aᵀ A - D² I` of a `d × d` numerator matrix `A`. -/
def shnpGram (s : ℕ) (D : ℤ) (A : ℕ → ℕ → ℤ) (d : ℕ) (j l : ℕ) : ℤ :=
  4 ^ s * ∑ r ∈ Finset.range d, A r j * A r l - if j = l then D ^ 2 else 0

/-- The diagonal word after `k` steps of fraction-free elimination on the stored matrix. -/
def bareissPivotWord (W d : ℕ) (H : ℕ → ℕ → ℤ) (k : ℕ) : List Bool :=
  blockOf W (loopN (bareissStrStep W d) k (matStr W H d d)) (k * d + k)

/-- Every diagonal word read after the preceding elimination steps is a positive integer. -/
def BareissPositive (W d : ℕ) (H : ℕ → ℕ → ℤ) : Prop :=
  ∀ k < d, msb (bareissPivotWord W d H k) = false ∧ bareissPivotWord W d H k ≠ word W 0

/-- The word of a fitting integer encodes a positive integer exactly when its sign bit is clear
and it is not the zero word. -/
theorem word_pos_iff {W : ℕ} {a : ℤ} (h : Fits W a) :
    (msb (word W a) = false ∧ word W a ≠ word W 0) ↔ 0 < a := by
  have h0 : Fits W 0 := by
    unfold Fits
    simp only [abs_zero]
    positivity
  rw [msb_word h]
  constructor
  · rintro ⟨hs, hz⟩
    have hs' : ¬ a < 0 := by simpa using hs
    rcases lt_trichotomy a 0 with hlt | heq | hgt
    · exact absurd hlt hs'
    · exact absurd (by rw [heq]) hz
    · exact hgt
  · intro hpos
    refine ⟨by simp [not_lt.mpr hpos.le], fun he => ?_⟩
    have := congrArg wordInt he
    rw [wordInt_word h, wordInt_word h0] at this
    omega

/-- **The elimination test decides positivity of all leading minors** of an integer matrix
whose bordered minors fit the words. -/
theorem bareissPositive_iff {W d U : ℕ} {H : ℕ → ℕ → ℤ}
    (hH : ∀ a < d, ∀ b < d, |H a b| ≤ U) (hW : (minorBound d U : ℤ) ^ 2 < 2 ^ (W - 1)) :
    BareissPositive W d H ↔ ∀ k < d, 0 < leadMinor H (k + 1) := by
  have hB1 : (1 : ℤ) ≤ minorBound d U := by exact_mod_cast one_le_minorBound d U
  have hword (k : ℕ) (hk : k < d) (hlead : ∀ l, 1 ≤ l → l < k → leadMinor H l ≠ 0) :
      bareissPivotWord W d H k = word W (leadMinor H (k + 1)) ∧
        Fits W (leadMinor H (k + 1)) := by
    refine ⟨?_, ?_⟩
    · unfold bareissPivotWord
      rw [bareissStrLoop_eq hk.le hH hlead hW, blockOf_matStr hk hk,
        (bareiss_int_eq_borderedMinor H k hlead).1 k k le_rfl le_rfl, borderedMinor_self]
    · unfold Fits
      calc
        |leadMinor H (k + 1)| ≤ minorBound d U := abs_leadMinor_le_minorBound (by omega) hH
        _ ≤ (minorBound d U : ℤ) ^ 2 := by nlinarith
        _ < 2 ^ (W - 1) := hW
  constructor
  · intro hpos k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hlead : ∀ l, 1 ≤ l → l < k → leadMinor H l ≠ 0 := by
        intro l h1 h2
        obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
        exact (ih j (by omega) (by omega)).ne'
      obtain ⟨he, hf⟩ := hword k hk hlead
      have := hpos k hk
      rw [he] at this
      exact (word_pos_iff hf).mp this
  · intro hpos k hk
    have hlead : ∀ l, 1 ≤ l → l < k → leadMinor H l ≠ 0 := by
      intro l h1 h2
      obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
      exact (hpos j (by omega)).ne'
    obtain ⟨he, hf⟩ := hword k hk hlead
    rw [he]
    exact (word_pos_iff hf).mpr (hpos k hk)

/-- The elimination test is polynomial-time on a polynomial-time matrix. -/
theorem bareissPositive_fpPred {W d : List Bool → ℕ} {H : List Bool → ℕ → ℕ → ℤ}
    (hW : UnaryFn W) (hd : UnaryFn d)
    (hH : WordFn (fun y => W (pairFst y)) fun y =>
      H (pairFst y) ((pairSnd y).length / d (pairFst y)) ((pairSnd y).length % d (pairFst y))) :
    FPPred fun x => BareissPositive (W x) (d x) (H x) := by
  have hW' : UnaryFn fun y => W (pairFst y) := hW.comp pairFst_mem_FP
  have hd' : UnaryFn fun y => d (pairFst y) := hd.comp pairFst_mem_FP
  have hX : (fun x => matStr (W x) (H x) (d x) (d x)) ∈ FP := matStr_mem_FP hd hd hH
  have hloop : (fun y => loopN (bareissStrStep (W (pairFst y)) (d (pairFst y)))
      (pairSnd y).length (matStr (W (pairFst y)) (H (pairFst y)) (d (pairFst y))
        (d (pairFst y)))) ∈ FP :=
    bareissStrLoop_mem_FP hW' hd' UnaryFn.idx (mem_FP_comp pairFst_mem_FP hX)
      fun _ => length_matStr _ _ _ _
  have hblock : (fun y => bareissPivotWord (W (pairFst y)) (d (pairFst y)) (H (pairFst y))
      (pairSnd y).length) ∈ FP :=
    blockOf_mem_FP hW' hloop ((UnaryFn.idx.mul hd').add UnaryFn.idx)
  have hmsb : FPPred fun y =>
      msb (bareissPivotWord (W (pairFst y)) (d (pairFst y)) (H (pairFst y))
        (pairSnd y).length) = true :=
    FPPred.of_flag (msb_mem_FP hblock)
  have hzero : FPPred fun y =>
      bareissPivotWord (W (pairFst y)) (d (pairFst y)) (H (pairFst y)) (pairSnd y).length =
        word (W (pairFst y)) 0 :=
    FPPred.eqString hblock (WordFn.zero hW')
  refine (FPPred.forall_lt hd (hmsb.not.and hzero.not)).of_iff fun x => ?_
  simp only [BareissPositive, pairFst_pair, pairSnd_pair, List.length_replicate,
    Bool.not_eq_true]

/-- The real Gram matrix of `A / D` shifted by `c² I`, scaled by `4ˢ D²`, is the integer matrix
`shnpGram`. -/
theorem shnpGram_cast {d s : ℕ} {D : ℤ} (hD : D ≠ 0) (A : ℕ → ℕ → ℤ) :
    (Matrix.of fun j l : Fin d => (shnpGram s D A d j l : ℝ)) =
      ((4 : ℝ) ^ s * (D : ℝ) ^ 2) •
        ((Matrix.of fun r j : Fin d => (A r j : ℝ) / D)ᵀ *
            Matrix.of (fun r j : Fin d => (A r j : ℝ) / D) -
          (((2 : ℝ) ^ s)⁻¹) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  have h4 : (4 : ℝ) ^ s = ((2 : ℝ) ^ s) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h2 : ((2 : ℝ) ^ s) ≠ 0 := by positivity
  ext j l
  simp only [shnpGram, of_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
    transpose_apply, one_apply, smul_eq_mul]
  push_cast
  rw [← Fin.sum_univ_eq_sum_range (fun r => (A r j : ℝ) * (A r l : ℝ)) d]
  have key : ∀ r : Fin d, (A r j : ℝ) / D * ((A r l : ℝ) / D) = (A r j * A r l) / D ^ 2 := by
    intro r
    field_simp
  simp_rw [key, ← Finset.sum_div, h4]
  by_cases h : j = l
  · subst h
    simp only [↓reduceIte]
    field_simp
  · have h' : (j : ℕ) ≠ (l : ℕ) := fun e => h (Fin.ext e)
    simp only [h, h', ↓reduceIte]
    field_simp
    ring

/-- **The integer least-singular-value test.** Some Euclidean unit vector is mapped by `A / D`
to norm at most `2⁻ˢ` exactly when not every leading minor of `shnpGram s D A d` of positive
order is positive. -/
theorem exists_small_image_iff_not_gramPositive {d s : ℕ} {D : ℤ} (hD : D ≠ 0)
    (A : ℕ → ℕ → ℤ) :
    (∃ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 ∧
        ‖toEuclideanLin (Matrix.of fun r j : Fin d => (A r j : ℝ) / D) e‖ ≤ ((2 : ℝ) ^ s)⁻¹) ↔
      ¬ ∀ k < d, 0 < leadMinor (shnpGram s D A d) (k + 1) := by
  rw [exists_small_image_iff_minor_nonpos _ (by positivity)]
  have hscale : (0 : ℝ) < (4 : ℝ) ^ s * (D : ℝ) ^ 2 := by
    have : (D : ℝ) ≠ 0 := by exact_mod_cast hD
    positivity
  have hminor (i : ℕ) (hi : i ≤ d) :
      ((leadMinor (shnpGram s D A d) i : ℤ) : ℝ) = ((4 : ℝ) ^ s * (D : ℝ) ^ 2) ^ i *
        (((Matrix.of fun r j : Fin d => (A r j : ℝ) / D)ᵀ *
            Matrix.of (fun r j : Fin d => (A r j : ℝ) / D) -
          (((2 : ℝ) ^ s)⁻¹) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).submatrix
            (Fin.castLE hi) (Fin.castLE hi)).det := by
    have hsm := Matrix.det_smul (((Matrix.of fun r j : Fin d => (A r j : ℝ) / D)ᵀ *
        Matrix.of (fun r j : Fin d => (A r j : ℝ) / D) -
          (((2 : ℝ) ^ s)⁻¹) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).submatrix
            (Fin.castLE hi) (Fin.castLE hi)) ((4 : ℝ) ^ s * (D : ℝ) ^ 2)
    rw [Fintype.card_fin] at hsm
    have hmat : (Matrix.of fun a b : Fin i => (shnpGram s D A d a b : ℝ)) =
        ((4 : ℝ) ^ s * (D : ℝ) ^ 2) • (((Matrix.of fun r j : Fin d => (A r j : ℝ) / D)ᵀ *
          Matrix.of (fun r j : Fin d => (A r j : ℝ) / D) -
            (((2 : ℝ) ^ s)⁻¹) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).submatrix
              (Fin.castLE hi) (Fin.castLE hi)) := by
      ext a b
      have h := congrFun (congrFun (shnpGram_cast (s := s) hD A) (Fin.castLE hi a))
        (Fin.castLE hi b)
      simpa using h
    rw [← hsm, ← hmat, leadMinor]
    exact RingHom.map_det (Int.castRingHom ℝ) _
  constructor
  · rintro ⟨i, hi, hdet⟩ hpos
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      simp at hdet
      exact absurd hdet (by norm_num)
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      have hp : (0 : ℝ) < ((leadMinor (shnpGram s D A d) (k + 1) : ℤ) : ℝ) := by
        exact_mod_cast hpos k (by omega)
      rw [hminor _ hi] at hp
      have := pos_of_mul_pos_right hp (pow_nonneg hscale.le _)
      linarith
  · intro hnot
    simp only [not_forall, not_lt] at hnot
    obtain ⟨k, hk, hle⟩ := hnot
    refine ⟨k + 1, by omega, ?_⟩
    have hle' : ((leadMinor (shnpGram s D A d) (k + 1) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hle
    rw [hminor _ (by omega)] at hle'
    by_contra hcon
    rw [not_le] at hcon
    have := mul_pos (pow_pos hscale (k + 1)) hcon
    linarith

end Sandwich
