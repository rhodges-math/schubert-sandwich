import SchubertSandwich.Paper.ShnpCheckParameters

/-! # The strong-hardness certificate check in polynomial time

The check (`Sandwich.ShnpAccepts`) accepts an input `pair 1ⁿ (pair 1ᴸ (pair w (pair z bits)))`
when `z` is a balanced triple of rank `n ≥ 2`, the word `w` has length `L`, every grid
numerator is at most `2^q`, every computed value coordinate is within `τ / 2` of the target, and
either a radial grid numerator is `0` or `2^q`, or not every leading principal minor of the
integer Gram matrix of the least-singular-value test is positive. The value comparisons are
exact integer comparisons after clearing the denominators `2^(a + 2)`, `2^(b d L)` and
`2^(T + 1)`. The minors are read from fraction-free elimination.

All tests are polynomial-time (`Sandwich.shnpAccepts_fpPred`).
-/

noncomputable section

namespace Sandwich

open Complexity ConditionalCounting Encodings LinearProgramming RelativizedClasses

/-- The cleared difference `(V 2ᴱ - N D) 2^(T + 1)` between the computed value and the target
in coordinate `i`. -/
def shnpValueDiff (b : Polynomial ℕ) (x : List Bool) (i : ℕ) : ℤ :=
  (shnpNum b x 0 i * 2 ^ shnpTargetExp b x - shnpTarget b x i * shnpDen b x) *
    2 ^ (shnpRadiusExp b x + 1)

/-- The cleared tolerance `D 2ᴱ`. -/
def shnpValueBound (b : Polynomial ℕ) (x : List Bool) : ℤ :=
  shnpDen b x * 2 ^ shnpTargetExp b x

/-- The integer Gram matrix `4^(T + 1) Aᵀ A - D² I` of the Jacobian numerators. -/
def shnpGramMatrix (b : Polynomial ℕ) (x : List Bool) : ℕ → ℕ → ℤ :=
  shnpGram (shnpRadiusExp b x + 1) (shnpDen b x) (fun r j => shnpNum b x (j + 1) r) (shnpDim x)

/-- **The certificate check.** -/
def ShnpAccepts (b : Polynomial ℕ) (x : List Bool) : Prop :=
  ValidPermutationTriple (shnpTriple x) ∧ inputIsBalanced (shnpTriple x) ∧
    inputDimension (shnpTriple x) = shnpRank x ∧ 2 ≤ shnpRank x ∧
    (shnpWord x).length = shnpLength x ∧
    (∀ i < shnpDim x, shnpField b x i ≤ 2 ^ shnpGrid b x) ∧
    (∀ i < shnpDim x, -shnpValueBound b x ≤ shnpValueDiff b x i ∧
      shnpValueDiff b x i ≤ shnpValueBound b x) ∧
    ((∃ i < shnpRank x * (shnpRank x - 1),
        shnpField b x i = 0 ∨ shnpField b x i = 2 ^ shnpGrid b x) ∨
      ¬ BareissPositive (shnpGramWidth b x) (shnpDim x) (shnpGramMatrix b x))

/-- The integer magnitudes in the value comparison. -/
theorem shnp_value_bounds {V N : ℤ} {Wc L E a T : ℕ} (hV : |V| ≤ 2 ^ Wc) (hN0 : 0 ≤ N)
    (hN : N ≤ 2 ^ (L + E)) :
    |(V * 2 ^ E - N * 2 ^ (a + 2)) * 2 ^ (T + 1)| ≤ 2 ^ (Wc + L + E + a + T + 4) ∧
      |(2 : ℤ) ^ (a + 2) * 2 ^ E| ≤ 2 ^ (Wc + L + E + a + T + 4) := by
  have h2 : (1 : ℤ) ≤ 2 := by norm_num
  have hA : |V * 2 ^ E| ≤ 2 ^ (Wc + L + E + a + 2) := by
    rw [abs_mul, abs_pow, abs_two]
    calc
      |V| * 2 ^ E ≤ 2 ^ Wc * 2 ^ E := by gcongr
      _ = 2 ^ (Wc + E) := by rw [pow_add]
      _ ≤ _ := pow_le_pow_right₀ h2 (by omega)
  have hB : |N * 2 ^ (a + 2)| ≤ 2 ^ (Wc + L + E + a + 2) := by
    rw [abs_mul, abs_pow, abs_two, abs_of_nonneg hN0]
    calc
      N * 2 ^ (a + 2) ≤ 2 ^ (L + E) * 2 ^ (a + 2) := by gcongr
      _ = 2 ^ (L + E + (a + 2)) := by rw [pow_add (2 : ℤ) (L + E)]
      _ ≤ _ := pow_le_pow_right₀ h2 (by omega)
  constructor
  · rw [abs_mul, abs_pow, abs_two]
    calc
      |V * 2 ^ E - N * 2 ^ (a + 2)| * 2 ^ (T + 1) ≤
          (2 ^ (Wc + L + E + a + 2) + 2 ^ (Wc + L + E + a + 2)) * 2 ^ (T + 1) := by
        gcongr
        exact (abs_sub _ _).trans (add_le_add hA hB)
      _ = 2 ^ (Wc + L + E + a + T + 4) := by
        rw [← two_mul, ← pow_succ', ← pow_add]
        congr 1
        omega
  · rw [abs_of_nonneg (by positivity), ← pow_add]
    exact pow_le_pow_right₀ h2 (by omega)

/-- The value comparisons fit the value width. -/
theorem shnpValue_fits (b : Polynomial ℕ) (x : List Bool) (i : ℕ) :
    Fits (shnpValueWidth b x) (shnpValueDiff b x i - shnpValueBound b x) ∧
      Fits (shnpValueWidth b x) (-shnpValueBound b x - shnpValueDiff b x i) := by
  obtain ⟨hN0, hN⟩ := shnpTargetNum_bounds (b.eval (shnpRank x)) (shnpDim x) (shnpLength x)
    (shnpWord x) i
  have hV : |shnpNum b x 0 i| ≤ 2 ^ shnpNumWidth b x := by
    have h := shnpNum_fits b x 0 i
    unfold Fits at h
    exact h.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
  obtain ⟨h1, h2⟩ := shnp_value_bounds (L := shnpLength x) (a := shnpPrecision b x)
    (T := shnpRadiusExp b x) hV hN0 hN.le
  have hsum : ∀ u v : ℤ, |u| ≤ 2 ^ (shnpNumWidth b x + shnpLength x + shnpTargetExp b x +
      shnpPrecision b x + shnpRadiusExp b x + 4) → |v| ≤ 2 ^ (shnpNumWidth b x +
      shnpLength x + shnpTargetExp b x + shnpPrecision b x + shnpRadiusExp b x + 4) →
      Fits (shnpValueWidth b x) (u - v) := by
    intro u v hu hv
    apply fits_of_abs_le_two_pow (E := shnpNumWidth b x + shnpLength x + shnpTargetExp b x +
      shnpPrecision b x + shnpRadiusExp b x + 5)
    · calc
        |u - v| ≤ |u| + |v| := abs_sub _ _
        _ ≤ _ := by rw [pow_succ]; linarith
    · unfold shnpValueWidth
      omega
  have hD : shnpValueBound b x = 2 ^ (shnpPrecision b x + 2) * 2 ^ shnpTargetExp b x := rfl
  have hX : shnpValueDiff b x i = (shnpNum b x 0 i * 2 ^ shnpTargetExp b x -
      shnpTarget b x i * 2 ^ (shnpPrecision b x + 2)) * 2 ^ (shnpRadiusExp b x + 1) := rfl
  refine ⟨hsum _ _ (hX ▸ h1) (hD ▸ h2), hsum _ _ ?_ (hX ▸ h1)⟩
  rw [abs_neg]
  exact hD ▸ h2

/-- The numerator width is at most the Gram width. -/
theorem shnpNumWidth_le_gramWidth (b : Polynomial ℕ) (x : List Bool) :
    shnpNumWidth b x ≤ shnpGramWidth b x := by
  have h1 : shnpNumWidth b x ≤ shnpGramEntryExp b x := by unfold shnpGramEntryExp; omega
  have h2 : shnpDim x + shnpGramEntryExp b x + 1 ≤
      (shnpDim x + shnpGramEntryExp b x + 1) * (shnpDim x + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  unfold shnpGramWidth
  omega

/-- The entries of the integer Gram matrix are polynomial-time words at the Gram width. -/
theorem shnpGramMatrix_wordFn (b : Polynomial ℕ) :
    WordFn (fun y => shnpGramWidth b (pairFst y)) fun y =>
      shnpGramMatrix b (pairFst y) ((pairSnd y).length / shnpDim (pairFst y))
        ((pairSnd y).length % shnpDim (pairFst y)) := by
  obtain ⟨-, -, hd, hT, -, -, -⟩ := shnpParameters_unary b pairFst_mem_FP
  obtain ⟨-, hW⟩ := shnpWidths_unary b pairFst_mem_FP
  have hj : UnaryFn fun y => (pairSnd y).length / shnpDim (pairFst y) := UnaryFn.idx.div hd
  have hl : UnaryFn fun y => (pairSnd y).length % shnpDim (pairFst y) := UnaryFn.idx.mod hd
  have hW1 : UnaryFn fun u => shnpGramWidth b (pairFst (pairFst u)) := hW.comp pairFst_mem_FP
  have hA (C : List Bool → ℕ) (hC : UnaryFn C) :
      WordFn (fun u => shnpGramWidth b (pairFst (pairFst u))) fun u =>
        shnpNum b (pairFst (pairFst u)) (C (pairFst u) + 1) (pairSnd u).length := by
    have h := shnpNum_wordFn b (X := fun u => pairFst (pairFst u)) ctx₂_mem_FP
      ((hC.comp pairFst_mem_FP).add (UnaryFn.const 1)) UnaryFn.idx
    exact h.widen hW1 (fun u => shnpNumWidth_le_gramWidth b _) (fun u => shnpNum_fits b _ _ _)
  have hsum := WordFn.sum hW hd (f := fun y r =>
    shnpNum b (pairFst y) ((pairSnd y).length / shnpDim (pairFst y) + 1) r *
      shnpNum b (pairFst y) ((pairSnd y).length % shnpDim (pairFst y) + 1) r)
    ((hA (fun y => (pairSnd y).length / shnpDim (pairFst y)) hj).mul
      (hA (fun y => (pairSnd y).length % shnpDim (pairFst y)) hl))
  have hfour := (WordFn.const hW 4).pow (hT.add (UnaryFn.const 1))
  have hden := (shnpDen_wordFn b pairFst_mem_FP hW).pow (UnaryFn.const 2)
  exact ((hfour.mul hsum).sub (WordFn.ite (FPPred.eq hj hl) hden (WordFn.zero hW))).of_eq
    fun y => rfl

/-- **The certificate check is polynomial-time.** -/
theorem shnpAccepts_fpPred (b : Polynomial ℕ) : FPPred (ShnpAccepts b) := by
  obtain ⟨hw, hZ, -, hn, hL⟩ := shnpFields_mem_FP
  obtain ⟨-, -, hd, -, -, -, -⟩ := shnpParameters_unary b (X := id) (by exact id_mem_FP)
  obtain ⟨-, -, hd1, hT1, hq1, hE1, -⟩ := shnpParameters_unary b pairFst_mem_FP
  obtain ⟨hV1, -⟩ := shnpWidths_unary b pairFst_mem_FP
  obtain ⟨-, hG⟩ := shnpWidths_unary b (X := id) (by exact id_mem_FP)
  have hfield := shnpField_directory b pairFst_mem_FP UnaryFn.index
  have htwo := DirectoryNat.twoPow hq1
  have hbound : FPPred fun y => shnpField b (pairFst y) (pairSnd y).length ≤
      2 ^ shnpGrid b (pairFst y) := hfield.le htwo
  have hdiff : WordFn (fun y => shnpValueWidth b (pairFst y)) fun y =>
      shnpValueDiff b (pairFst y) (pairSnd y).length := by
    have hnum := (shnpNum_wordFn b pairFst_mem_FP (UnaryFn.const 0) UnaryFn.index).widen hV1
      (fun y => by unfold shnpValueWidth; omega) (fun y => shnpNum_fits b _ _ _)
    have hpowE := (WordFn.const hV1 2).pow hE1
    have htarget := shnpTarget_wordFn b pairFst_mem_FP hV1 UnaryFn.index
    have hden := shnpDen_wordFn b pairFst_mem_FP hV1
    have hpowT := (WordFn.const hV1 2).pow (hT1.add (UnaryFn.const 1))
    exact (((hnum.mul hpowE).sub (htarget.mul hden)).mul hpowT).of_eq fun y => rfl
  have hbd : WordFn (fun y => shnpValueWidth b (pairFst y)) fun y =>
      shnpValueBound b (pairFst y) :=
    ((shnpDen_wordFn b pairFst_mem_FP hV1).mul ((WordFn.const hV1 2).pow hE1)).of_eq
      fun y => rfl
  have hvalue : FPPred fun y =>
      -shnpValueBound b (pairFst y) ≤ shnpValueDiff b (pairFst y) (pairSnd y).length ∧
        shnpValueDiff b (pairFst y) (pairSnd y).length ≤ shnpValueBound b (pairFst y) :=
    (FPPred.le_of_wordFn hbd.neg hdiff fun y => (shnpValue_fits b _ _).2).and
      (FPPred.le_of_wordFn hdiff hbd fun y => (shnpValue_fits b _ _).1)
  have hface : FPPred fun y => shnpField b (pairFst y) (pairSnd y).length = 0 ∨
      shnpField b (pairFst y) (pairSnd y).length = 2 ^ shnpGrid b (pairFst y) :=
    (hfield.eq (DirectoryNat.constant 0)).or (hfield.eq htwo)
  have hgram := bareissPositive_fpPred hG hd (shnpGramMatrix_wordFn b)
  refine ((validPermutationTriple_fpPred.comp hZ).and ((inputIsBalanced_fpPred.comp hZ).and
    ((FPPred.eq (inputDimension_unary hZ) hn).and ((FPPred.le (UnaryFn.const 2) hn).and
      ((FPPred.eq (UnaryFn.length hw) hL).and ((FPPred.forall_lt hd hbound).and
        ((FPPred.forall_lt hd hvalue).and
          ((FPPred.exists_lt (hn.mul (hn.sub (UnaryFn.const 1))) hface).or
            hgram.not)))))))).of_iff fun x => ?_
  simp only [ShnpAccepts, pairFst_pair, pairSnd_pair, List.length_replicate, id]

end Sandwich
