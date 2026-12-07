import SchubertSandwich.LinearProgramming.Matrix.BareissFP
import SchubertSandwich.LinearProgramming.Vectors.Loop
import SchubertSandwich.LinearProgramming.Matrix.Inverse

/-!
# Polynomial-time programs for Gram-based inversion

The input integer matrix occupies fixed-width row-major words. Gram entries use only
modular sums and products; bordered fraction-free loops will supply common inverse numerators.
-/

namespace LinearProgramming

open Complexity

/-- One entry of the column Gram matrix, computed directly from the stored input matrix. -/
def columnGramEntryStr (W d : ℕ) (x : List Bool) (i j : ℕ) : List Bool :=
  sumWords W (fun k => wmul (blockOf W x (k * d + i)) (blockOf W x (k * d + j))) d

/-- Store the complete column Gram matrix at the same working width. -/
def columnGramStr (W d : ℕ) (x : List Bool) : List Bool :=
  (List.range (d * d)).flatMap (fun q => columnGramEntryStr W d x (q / d) (q % d))


/-- A raw column-Gram entry is polynomial-time for polynomially bounded indices. -/
theorem columnGramEntryStr_mem_FP {W D I J : List Bool → ℕ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hD : UnaryFn D) (hI : UnaryFn I) (hJ : UnaryFn J) (hX : X ∈ FP) :
    (fun z => columnGramEntryStr (W z) (D z) (X z) (I z) (J z)) ∈ FP := by
  apply sumWords_mem_FP hW hD
  · exact wmul_mem_FP
      (blockOf_mem_FP (hW.comp pairFst_mem_FP) (mem_FP_comp pairFst_mem_FP hX)
        ((UnaryFn.idx.mul (hD.comp pairFst_mem_FP)).add (hI.comp pairFst_mem_FP)))
      (blockOf_mem_FP (hW.comp pairFst_mem_FP) (mem_FP_comp pairFst_mem_FP hX)
        ((UnaryFn.idx.mul (hD.comp pairFst_mem_FP)).add (hJ.comp pairFst_mem_FP)))
  · intro z i
    simp only [length_wmul, length_blockOf]

/-- The complete raw column Gram matrix is polynomial-time. -/
theorem columnGramStr_mem_FP {W D : List Bool → ℕ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hD : UnaryFn D) (hX : X ∈ FP) :
    (fun z => columnGramStr (W z) (D z) (X z)) ∈ FP :=
  flatMap_range_mem_FP' (hD.mul hD)
    (columnGramEntryStr_mem_FP (hW.comp pairFst_mem_FP) (hD.comp pairFst_mem_FP)
      (UnaryFn.idx.div (hD.comp pairFst_mem_FP))
      (UnaryFn.idx.mod (hD.comp pairFst_mem_FP)) (mem_FP_comp pairFst_mem_FP hX))

/-- Reading an encoded input matrix computes the exact word of its integer Gram entry. -/
theorem columnGramEntryStr_matStr (W d : ℕ) (B : ℕ → ℕ → ℤ)
    {i j : ℕ} (hi : i < d) (hj : j < d) :
    columnGramEntryStr W d (matStr W B d d) i j =
      word W (∑ k ∈ Finset.range d, B k i * B k j) := by
  apply sumWords_eq
  intro k hk
  rw [blockOf_matStr hk hi, blockOf_matStr hk hj, wmul_word]

/-- The complete raw Gram program represents the exact integer column Gram matrix. -/
theorem columnGramStr_matStr (W d : ℕ) (B : ℕ → ℕ → ℤ) :
    columnGramStr W d (matStr W B d d) =
      matStr W (fun i j => ∑ k ∈ Finset.range d, B k i * B k j) d d := by
  apply flatMap_range_eq_vecStr
  intro q hq
  have hd : 0 < d := by nlinarith
  exact columnGramEntryStr_matStr W d B
    ((Nat.div_lt_iff_lt_mul hd).2 hq) (Nat.mod_lt _ hd)

/-- Adjoin the two selected coordinate vectors to a stored Gram matrix. -/
def borderGramEntryStr (W d : ℕ) (G : List Bool) (i j a b : ℕ) : List Bool :=
  if a < d then
    if b < d then blockOf W G (a * d + b) else word W (if a = j then 1 else 0)
  else if b < d then word W (if b = i then 1 else 0) else word W 0

/-- The complete bordered Gram matrix, including its zero bottom-right corner. -/
def borderGramStr (W d : ℕ) (G : List Bool) (i j : ℕ) : List Bool :=
  (List.range ((d + 1) * (d + 1))).flatMap fun q =>
    borderGramEntryStr W d G i j (q / (d + 1)) (q % (d + 1))

/-- Compute a bordered column Gram matrix directly from the stored integer input. -/
def inverseBorderStr (W d : ℕ) (X : List Bool) (i j : ℕ) : List Bool :=
  borderGramStr W d (columnGramStr W d X) i j

/-- Every bordered entry retains one working word. -/
theorem length_borderGramEntryStr (W d : ℕ) (G : List Bool) (i j a b : ℕ) :
    (borderGramEntryStr W d G i j a b).length = W := by
  unfold borderGramEntryStr
  split_ifs <;> simp only [length_blockOf, length_word]

/-- The bordered matrix occupies exactly `(d+1)²` working words. -/
theorem length_borderGramStr (W d : ℕ) (G : List Bool) (i j : ℕ) :
    (borderGramStr W d G i j).length = (d + 1) * (d + 1) * W :=
  length_flatMap_range_const _ _ _ fun _ => length_borderGramEntryStr _ _ _ _ _ _ _

/-- One bordered Gram entry is polynomial-time from the matrix and selected indices. -/
theorem borderGramEntryStr_mem_FP {W D I J A B : List Bool → ℕ}
    {G : List Bool → List Bool}
    (hW : UnaryFn W) (hD : UnaryFn D) (hI : UnaryFn I) (hJ : UnaryFn J)
    (hA : UnaryFn A) (hB : UnaryFn B) (hG : G ∈ FP) :
    (fun z => borderGramEntryStr (W z) (D z) (G z) (I z) (J z) (A z) (B z)) ∈ FP :=
  FPPred.ite_mem_FP (FPPred.lt hA hD)
    (FPPred.ite_mem_FP (FPPred.lt hB hD)
      (blockOf_mem_FP hW hG ((hA.mul hD).add hB))
      (WordFn.ite (FPPred.eq hA hJ) (WordFn.const hW 1) (WordFn.const hW 0)))
    (FPPred.ite_mem_FP (FPPred.lt hB hD)
      (WordFn.ite (FPPred.eq hB hI) (WordFn.const hW 1) (WordFn.const hW 0))
      (WordFn.const hW 0))

/-- The complete bordered Gram matrix is polynomial-time. -/
theorem borderGramStr_mem_FP {W D I J : List Bool → ℕ} {G : List Bool → List Bool}
    (hW : UnaryFn W) (hD : UnaryFn D) (hI : UnaryFn I) (hJ : UnaryFn J) (hG : G ∈ FP) :
    (fun z => borderGramStr (W z) (D z) (G z) (I z) (J z)) ∈ FP :=
  flatMap_range_mem_FP' ((hD.add (UnaryFn.const 1)).mul (hD.add (UnaryFn.const 1)))
    (borderGramEntryStr_mem_FP (hW.comp pairFst_mem_FP) (hD.comp pairFst_mem_FP)
      (hI.comp pairFst_mem_FP) (hJ.comp pairFst_mem_FP)
      (UnaryFn.idx.div ((hD.comp pairFst_mem_FP).add (UnaryFn.const 1)))
      (UnaryFn.idx.mod ((hD.comp pairFst_mem_FP).add (UnaryFn.const 1)))
      (mem_FP_comp pairFst_mem_FP hG))

/-- Computing a border directly from the input matrix is polynomial-time. -/
theorem inverseBorderStr_mem_FP {W D I J : List Bool → ℕ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hD : UnaryFn D) (hI : UnaryFn I) (hJ : UnaryFn J) (hX : X ∈ FP) :
    (fun z => inverseBorderStr (W z) (D z) (X z) (I z) (J z)) ∈ FP :=
  borderGramStr_mem_FP hW hD hI hJ (columnGramStr_mem_FP hW hD hX)

/-- The border program inserts the intended integer coordinate vectors. -/
theorem borderGramEntryStr_matStr (W d : ℕ) (G : ℕ → ℕ → ℤ) (i j a b : ℕ) :
    borderGramEntryStr W d (matStr W G d d) i j a b = word W
      (if a < d then if b < d then G a b else if a = j then 1 else 0
       else if b < d then if b = i then 1 else 0 else 0) := by
  unfold borderGramEntryStr
  split_ifs with ha hb haj hb' hbi
  · exact blockOf_matStr ha hb
  all_goals rfl

/-- The full border representation agrees with its integer matrix entry formula. -/
theorem borderGramStr_matStr (W d : ℕ) (G : ℕ → ℕ → ℤ) (i j : ℕ) :
    borderGramStr W d (matStr W G d d) i j = matStr W
      (fun a b => if a < d then if b < d then G a b else if a = j then 1 else 0
        else if b < d then if b = i then 1 else 0 else 0) (d + 1) (d + 1) := by
  apply flatMap_range_eq_vecStr
  intro q _
  exact borderGramEntryStr_matStr W d G i j _ _

/-- Every direct border program has the fixed matrix length required by the elimination loop. -/
theorem length_inverseBorderStr (W d : ℕ) (X : List Bool) (i j : ℕ) :
    (inverseBorderStr W d X i j).length = (d + 1) * (d + 1) * W :=
  length_borderGramStr _ _ _ _ _

/-- The direct border program is the representation of the canonical algebraic border. -/
theorem inverseBorderStr_matStr (W d : ℕ) (B : ℕ → ℕ → ℤ) (i j : ℕ) :
    inverseBorderStr W d (matStr W B d d) i j =
      matStr W (inverseBorder B d i j) (d + 1) (d + 1) := by
  unfold inverseBorderStr
  rw [columnGramStr_matStr, borderGramStr_matStr]
  congr 1
  funext a b
  unfold inverseBorder inverseGram gram
  split_ifs
  · exact (Fin.sum_univ_eq_sum_range (fun k => B k a * B k b) d).symm
  all_goals rfl

/-- A raw Gram pivot after its corresponding prefix of fraction-free elimination. -/
def inversePivotStr (W d : ℕ) (X : List Bool) (k : ℕ) : List Bool :=
  blockOf W (loopN (bareissStrStep W (d + 1)) k (inverseBorderStr W d X 0 0))
    (k * (d + 1) + k)

/-- The shared inverse denominator, with the empty-matrix value one. -/
def inverseDenStr (W d : ℕ) (X : List Bool) : List Bool :=
  if d = 0 then word W 1 else inversePivotStr W d X (d - 1)

/-- The signed bottom-right bordered determinant that supplies a Gram inverse cofactor. -/
def inverseCofactorStr (W d : ℕ) (X : List Bool) (i j : ℕ) : List Bool :=
  wneg (blockOf W
    (loopN (bareissStrStep W (d + 1)) d (inverseBorderStr W d X i j))
    (d * (d + 1) + d))

/-- Accept precisely when every stored Gram pivot is nonzero. -/
def inverseRegular (W d : ℕ) (X : List Bool) : Prop :=
  ∀ k < d, inversePivotStr W d X k ≠ word W 0

/-- Each raw pivot prefix is polynomial-time, even when a matrix is singular. -/
theorem inversePivotStr_mem_FP {W D K : List Bool → ℕ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hD : UnaryFn D) (hK : UnaryFn K) (hX : X ∈ FP) :
    (fun z => inversePivotStr (W z) (D z) (X z) (K z)) ∈ FP := by
  have hborder := inverseBorderStr_mem_FP hW hD (UnaryFn.const 0) (UnaryFn.const 0) hX
  have hloop := bareissStrLoop_mem_FP hW (hD.add (UnaryFn.const 1)) hK hborder
    (fun z => length_inverseBorderStr _ _ _ _ _)
  exact blockOf_mem_FP hW hloop ((hK.mul (hD.add (UnaryFn.const 1))).add hK)

/-- The shared denominator program is polynomial-time, including the empty case. -/
theorem inverseDenStr_mem_FP {W D : List Bool → ℕ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hD : UnaryFn D) (hX : X ∈ FP) :
    (fun z => inverseDenStr (W z) (D z) (X z)) ∈ FP :=
  FPPred.ite_mem_FP (FPPred.eq hD (UnaryFn.const 0)) (WordFn.const hW 1)
    (inversePivotStr_mem_FP hW hD (hD.sub (UnaryFn.const 1)) hX)

/-- Every selected raw bordered cofactor is polynomial-time. -/
theorem inverseCofactorStr_mem_FP {W D I J : List Bool → ℕ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hD : UnaryFn D) (hI : UnaryFn I) (hJ : UnaryFn J) (hX : X ∈ FP) :
    (fun z => inverseCofactorStr (W z) (D z) (X z) (I z) (J z)) ∈ FP := by
  have hborder := inverseBorderStr_mem_FP hW hD hI hJ hX
  have hloop := bareissStrLoop_mem_FP hW (hD.add (UnaryFn.const 1)) hD hborder
    (fun z => length_inverseBorderStr _ _ _ _ _)
  exact wneg_mem_FP (blockOf_mem_FP hW hloop
    ((hD.mul (hD.add (UnaryFn.const 1))).add hD))

/-- The complete nonzero-pivot guard is a polynomial-time predicate. -/
theorem inverseRegular_fpPred {W D : List Bool → ℕ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hD : UnaryFn D) (hX : X ∈ FP) :
    FPPred fun z => inverseRegular (W z) (D z) (X z) := by
  have hp := FPPred.forall_lt hD (FPPred.eqString
    (inversePivotStr_mem_FP (hW.comp pairFst_mem_FP) (hD.comp pairFst_mem_FP) UnaryFn.idx
      (mem_FP_comp pairFst_mem_FP hX)) (WordFn.const (hW.comp pairFst_mem_FP) 0)).not
  simpa only [inverseRegular, pairFst_pair, pairSnd_pair, List.length_replicate,
    Function.comp_apply] using hp

/-- Every prefix with nonzero previous minors computes the next exact Gram pivot word. -/
theorem inversePivotStr_matStr (W d U : ℕ) (B : ℕ → ℕ → ℤ) {k : ℕ} (hk : k < d)
    (hH : ∀ a < d + 1, ∀ b < d + 1, |inverseBorder B d 0 0 a b| ≤ U)
    (hlead : ∀ l, 1 ≤ l → l < k → leadMinor (inverseGram B d) l ≠ 0)
    (hwidth : (minorBound (d + 1) U : ℤ) ^ 2 < 2 ^ (W - 1)) :
    inversePivotStr W d (matStr W B d d) k = word W (leadMinor (inverseGram B d) (k + 1)) := by
  have hb : ∀ l, 1 ≤ l → l < k → leadMinor (inverseBorder B d 0 0) l ≠ 0 := by
    intro l h₁ h₂
    rw [inverseBorder_leadMinor B d 0 0 l (by omega)]
    exact hlead l h₁ h₂
  unfold inversePivotStr
  rw [inverseBorderStr_matStr,
    bareissStrLoop_eq (by omega : k ≤ d + 1) hH hb hwidth,
    blockOf_matStr (by omega : k < d + 1) (by omega : k < d + 1)]
  rw [(bareiss_int_eq_borderedMinor (inverseBorder B d 0 0) k hb).1 k k le_rfl le_rfl,
    borderedMinor_self, inverseBorder_leadMinor B d 0 0 (k + 1) (by omega)]

/-- The cofactor program computes the canonical signed bordered determinant for regular input. -/
theorem inverseCofactorStr_matStr (W d U : ℕ) (B : ℕ → ℕ → ℤ) (i j : ℕ)
    (hB : (Matrix.of fun a b : Fin d => B a b).det ≠ 0)
    (hH : ∀ a < d + 1, ∀ b < d + 1, |inverseBorder B d i j a b| ≤ U)
    (hwidth : (minorBound (d + 1) U : ℤ) ^ 2 < 2 ^ (W - 1)) :
    inverseCofactorStr W d (matStr W B d d) i j = word W (inverseCofactor B d i j) := by
  have hb : ∀ l, 1 ≤ l → l < d → leadMinor (inverseBorder B d i j) l ≠ 0 := by
    intro l _ hl
    exact (inverseBorder_leadMinor_pos B d i j hB (by omega : l ≤ d)).ne'
  unfold inverseCofactorStr
  rw [inverseBorderStr_matStr,
    bareissStrLoop_eq (by omega : d ≤ d + 1) hH hb hwidth,
    blockOf_matStr (by omega : d < d + 1) (by omega : d < d + 1)]
  rw [(bareiss_int_eq_borderedMinor (inverseBorder B d i j) d hb).1 d d le_rfl le_rfl,
    wneg_word]
  rfl

/-- Passing the total raw pivot guard implies that the matrix is nonsingular. -/
theorem inverseRegular_nonsingular (W d U : ℕ) (B : ℕ → ℕ → ℤ)
    (hH : ∀ a < d + 1, ∀ b < d + 1, |inverseBorder B d 0 0 a b| ≤ U)
    (hwidth : (minorBound (d + 1) U : ℤ) ^ 2 < 2 ^ (W - 1))
    (hguard : inverseRegular W d (matStr W B d d)) :
    (Matrix.of fun a b : Fin d => B a b).det ≠ 0 := by
  have hprefix : ∀ l, l ≤ d → leadMinor (inverseGram B d) l ≠ 0 := by
    intro l
    induction l using Nat.strong_induction_on with
    | h l ih =>
      intro hl
      cases l with
      | zero => simp only [leadMinor_zero, ne_eq, one_ne_zero, not_false_eq_true]
      | succ k =>
        have hk : k < d := by omega
        have hp := inversePivotStr_matStr W d U B hk hH
          (fun m _ hm => ih m (by omega) (by omega)) hwidth
        intro hz
        apply hguard k hk
        rw [hp, hz]
  have hden : inverseDen B d ≠ 0 := hprefix d le_rfl
  rw [inverseDen_eq_det_sq] at hden
  intro hz
  exact hden (by rw [hz]; norm_num)

/-- Every nonsingular input passes the pivot guard at the certified elimination width. -/
theorem inverseRegular_of_nonsingular (W d U : ℕ) (B : ℕ → ℕ → ℤ)
    (hH : ∀ a < d + 1, ∀ b < d + 1, |inverseBorder B d 0 0 a b| ≤ U)
    (hwidth : (minorBound (d + 1) U : ℤ) ^ 2 < 2 ^ (W - 1))
    (hB : (Matrix.of fun a b : Fin d => B a b).det ≠ 0) :
    inverseRegular W d (matStr W B d d) := by
  intro k hk
  have hlead : ∀ l, 1 ≤ l → l < k → leadMinor (inverseGram B d) l ≠ 0 := by
    intro l _ hl
    exact (inverseGram_leadMinor_pos B d hB (by omega : l ≤ d)).ne'
  rw [inversePivotStr_matStr W d U B hk hH hlead hwidth]
  have hab := abs_leadMinor_le_minorBound (H := inverseBorder B d 0 0)
    (U := U) (n := d + 1) (k := k + 1) (by omega) hH
  rw [inverseBorder_leadMinor B d 0 0 (k + 1) (by omega)] at hab
  have hm : (1 : ℤ) ≤ minorBound (d + 1) U := by
    exact_mod_cast one_le_minorBound (d + 1) U
  have hfit : Fits W (leadMinor (inverseGram B d) (k + 1)) := by
    unfold Fits
    exact hab.trans_lt ((by nlinarith : (minorBound (d + 1) U : ℤ) ≤
      (minorBound (d + 1) U : ℤ) ^ 2).trans_lt hwidth)
  intro heq
  have hz := congrArg wordInt heq
  rw [wordInt_word hfit, wordInt_word (fits_zero W)] at hz
  exact (inverseGram_leadMinor_pos B d hB (by omega : k + 1 ≤ d)).ne' hz

/-- The raw polynomial-time guard decides nonsingularity at the certified width. -/
theorem inverseRegular_iff (W d U : ℕ) (B : ℕ → ℕ → ℤ)
    (hH : ∀ a < d + 1, ∀ b < d + 1, |inverseBorder B d 0 0 a b| ≤ U)
    (hwidth : (minorBound (d + 1) U : ℤ) ^ 2 < 2 ^ (W - 1)) :
    inverseRegular W d (matStr W B d d) ↔
      (Matrix.of fun a b : Fin d => B a b).det ≠ 0 :=
  ⟨inverseRegular_nonsingular W d U B hH hwidth,
    inverseRegular_of_nonsingular W d U B hH hwidth⟩

/-- The denominator program computes the canonical positive Gram determinant on regular input. -/
theorem inverseDenStr_matStr (W d U : ℕ) (B : ℕ → ℕ → ℤ)
    (hH : ∀ a < d + 1, ∀ b < d + 1, |inverseBorder B d 0 0 a b| ≤ U)
    (hwidth : (minorBound (d + 1) U : ℤ) ^ 2 < 2 ^ (W - 1))
    (hB : (Matrix.of fun a b : Fin d => B a b).det ≠ 0) :
    inverseDenStr W d (matStr W B d d) = word W (inverseDen B d) := by
  by_cases hd : d = 0
  · subst d
    simp only [inverseDenStr, ite_true, inverseDen, leadMinor_zero]
  · have hlead : ∀ l, 1 ≤ l → l < d - 1 → leadMinor (inverseGram B d) l ≠ 0 := by
      intro l _ hl
      exact (inverseGram_leadMinor_pos B d hB (by omega : l ≤ d)).ne'
    rw [inverseDenStr, ite_eq_right hd,
      inversePivotStr_matStr W d U B (by omega : d - 1 < d) hH hlead hwidth]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
    rfl

/-- Accumulate one scaled inverse numerator using the common Gram denominator. -/
def inverseNumStr (W d : ℕ) (X : List Bool) (D : ℤ) (i j : ℕ) : List Bool :=
  wmul (word W D) (sumWords W (fun k =>
    wmul (inverseCofactorStr W d X i k) (blockOf W X (j * d + k))) d)

/-- Every raw cofactor has one working word. -/
theorem length_inverseCofactorStr (W d : ℕ) (X : List Bool) (i j : ℕ) :
    (inverseCofactorStr W d X i j).length = W := by
  simp only [inverseCofactorStr, length_wneg, length_blockOf]

/-- The complete scaled inverse numerator computation is polynomial-time. -/
theorem inverseNumStr_mem_FP {W D I J : List Bool → ℕ} {Scale : List Bool → ℤ}
    {X : List Bool → List Bool}
    (hW : UnaryFn W) (hD : UnaryFn D) (hI : UnaryFn I) (hJ : UnaryFn J)
    (hScale : WordFn W Scale) (hX : X ∈ FP) :
    (fun z => inverseNumStr (W z) (D z) (X z) (Scale z) (I z) (J z)) ∈ FP := by
  apply wmul_mem_FP hScale
  apply sumWords_mem_FP hW hD
  · exact wmul_mem_FP
      (inverseCofactorStr_mem_FP (hW.comp pairFst_mem_FP) (hD.comp pairFst_mem_FP)
        (hI.comp pairFst_mem_FP) UnaryFn.idx (mem_FP_comp pairFst_mem_FP hX))
      (blockOf_mem_FP (hW.comp pairFst_mem_FP) (mem_FP_comp pairFst_mem_FP hX)
        (((hJ.comp pairFst_mem_FP).mul (hD.comp pairFst_mem_FP)).add UnaryFn.idx))
  · intro z k
    simp only [length_wmul, length_inverseCofactorStr]

/-- The raw numerator program gives the canonical integer numerator on every regular input. -/
theorem inverseNumStr_matStr (W d U : ℕ) (B : ℕ → ℕ → ℤ) (D : ℤ) (i j : ℕ)
    (hj : j < d) (hB : (Matrix.of fun a b : Fin d => B a b).det ≠ 0)
    (hH : ∀ k < d, ∀ a < d + 1, ∀ b < d + 1, |inverseBorder B d i k a b| ≤ U)
    (hwidth : (minorBound (d + 1) U : ℤ) ^ 2 < 2 ^ (W - 1)) :
    inverseNumStr W d (matStr W B d d) D i j = word W (inverseNum B d D i j) := by
  have hsum : sumWords W (fun k =>
      wmul (inverseCofactorStr W d (matStr W B d d) i k)
        (blockOf W (matStr W B d d) (j * d + k))) d =
      word W (∑ k ∈ Finset.range d, inverseCofactor B d i k * B j k) := by
    apply sumWords_eq
    intro k hk
    rw [inverseCofactorStr_matStr W d U B i k hB (hH k hk) hwidth,
      blockOf_matStr hj hk, wmul_word]
  unfold inverseNumStr
  rw [hsum, wmul_word]
  congr 1
  unfold inverseNum
  exact congrArg (fun z : ℤ => D * z)
    (Fin.sum_univ_eq_sum_range (fun k => inverseCofactor B d i k * B j k) d).symm

end LinearProgramming
