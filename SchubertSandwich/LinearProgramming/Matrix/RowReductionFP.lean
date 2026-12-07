import SchubertSandwich.LinearProgramming.Matrix.RowReductionSearch
import SchubertSandwich.LinearProgramming.Matrix.InverseSums

/-!
# Polynomial-time deterministic row computations

Serialized integer matrices supply the Gram prefixes, their first zero pivot and the
bordered numerators of the distinguished kernel relation. Every search is bounded by the
active matrix dimension.
-/

open Complexity Matrix

namespace LinearProgramming

private theorem transpose_matrix_mem_FP {W Dim : List Bool → ℕ}
    {B : List Bool → ℕ → ℕ → ℤ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hd : UnaryFn Dim) (hX : X ∈ FP)
    (hrep : ∀ z, X z = matStr (W z) (B z) (Dim z) (Dim z)) :
    (fun z => matStr (W z) (fun a b => B z b a) (Dim z) (Dim z)) ∈ FP := by
  have hentry := WordFn.readMat_total
    (M := fun y => B (pairFst y))
    (mem_FP_comp pairFst_mem_FP hX) hW.lift hd.lift hd.lift
    (UnaryFn.index.mod hd.lift) (UnaryFn.index.div hd.lift)
    (fun y => hrep (pairFst y))
  have hmat := matStr_mem_FP
    (M := fun z a b => if b < Dim z ∧ a < Dim z then B z b a else 0) hd hd hentry
  apply mem_FP_of_eq hmat
  intro z
  apply matStr_congr
  intro a ha b hb
  exact ite_eq_left ⟨hb, ha⟩

private theorem rowGram_matrix_mem_FP {W Dim : List Bool → ℕ}
    {B : List Bool → ℕ → ℕ → ℤ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hd : UnaryFn Dim) (hX : X ∈ FP)
    (hrep : ∀ z, X z = matStr (W z) (B z) (Dim z) (Dim z)) :
    (fun z => matStr (W z) (gram (B z) (Dim z)) (Dim z) (Dim z)) ∈ FP := by
  have htranspose := transpose_matrix_mem_FP hW hd hX hrep
  have hprogram := columnGramStr_mem_FP hW hd htranspose
  apply mem_FP_of_eq hprogram
  intro z
  rw [columnGramStr_matStr]
  apply matStr_congr
  intro a _ b _
  exact (Fin.sum_univ_eq_sum_range (fun k => B z a k * B z b k) (Dim z)).symm

/-- The deterministic first dependent row is polynomial-time from a serialized integer matrix. -/
theorem firstDependentRow_unary {W Dim U V : List Bool → ℕ}
    {B : List Bool → ℕ → ℕ → ℤ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hd : UnaryFn Dim) (hX : X ∈ FP)
    (hrep : ∀ z, X z = matStr (W z) (B z) (Dim z) (Dim z))
    (hB : ∀ z a, a < Dim z → ∀ b, b < Dim z → |B z a b| ≤ (2 : ℤ) ^ U z)
    (hwidth : ∀ z, inverseWordWidth (Dim z) (U z) (V z) ≤ W z) :
    UnaryFn fun z => firstDependentRow (B z) (Dim z) := by
  have htranspose := transpose_matrix_mem_FP hW hd hX hrep
  exact (firstZeroGramPivot_unary hW hd htranspose).of_eq fun z =>
    firstZeroGramPivot_matStr_eq (hB z) (hwidth z)

private theorem rowRelationBorder_entry_wordFn {W Dim K I A C : List Bool → ℕ}
    {B : List Bool → ℕ → ℕ → ℤ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hd : UnaryFn Dim) (hk : UnaryFn K) (hi : UnaryFn I)
    (ha : UnaryFn A) (hc : UnaryFn C) (hX : X ∈ FP)
    (hrep : ∀ z, X z = matStr (W z) (B z) (Dim z) (Dim z))
    (hK : ∀ z, K z < Dim z ∨ K z = 0) :
    WordFn W fun z => rowRelationBorder (B z) (Dim z) (K z) (I z) (A z) (C z) := by
  have hgram := rowGram_matrix_mem_FP hW hd hX hrep
  have hreadAC := WordFn.readMat_total hgram hW hd hd ha hc (fun _ => rfl)
  have hreadAK := WordFn.readMat_total hgram hW hd hd ha hk (fun _ => rfl)
  have hzero := WordFn.zero hW
  have hone := WordFn.ofNat hW (UnaryFn.const 1)
  have htop := WordFn.ite (FPPred.lt hc hk) hreadAC
    (WordFn.ite (FPPred.eq hc hk) hreadAK hzero)
  have hbottom := WordFn.ite ((FPPred.eq ha hk).and (FPPred.lt hc hk))
    (WordFn.ite (FPPred.eq hc hi) hone hzero) hzero
  apply (WordFn.ite (FPPred.lt ha hk) htop hbottom).of_eq
  intro z
  unfold rowRelationBorder
  rcases hK z with hKz | hKz
  all_goals split_ifs <;> simp_all <;> omega

private theorem safe_prefix_unary {W Dim U V : List Bool → ℕ}
    {B : List Bool → ℕ → ℕ → ℤ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hd : UnaryFn Dim) (hX : X ∈ FP)
    (hrep : ∀ z, X z = matStr (W z) (B z) (Dim z) (Dim z))
    (hB : ∀ z a, a < Dim z → ∀ b, b < Dim z → |B z a b| ≤ (2 : ℤ) ^ U z)
    (hwidth : ∀ z, inverseWordWidth (Dim z) (U z) (V z) ≤ W z) :
    UnaryFn fun z => if firstDependentRow (B z) (Dim z) < Dim z then
      firstDependentRow (B z) (Dim z) else Dim z - 1 := by
  have hk := firstDependentRow_unary hW hd hX hrep hB hwidth
  exact UnaryFn.ite (FPPred.lt hk hd) hk (hd.sub (UnaryFn.const 1))

private theorem rowRelationNumerator_wordFn {W Dim K U V I : List Bool → ℕ}
    {B : List Bool → ℕ → ℕ → ℤ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hd : UnaryFn Dim) (hk : UnaryFn K) (hi : UnaryFn I)
    (hX : X ∈ FP) (hrep : ∀ z, X z = matStr (W z) (B z) (Dim z) (Dim z))
    (hB : ∀ z a, a < Dim z → ∀ b, b < Dim z → |B z a b| ≤ (2 : ℤ) ^ U z)
    (hwidth : ∀ z, inverseWordWidth (Dim z) (U z) (V z) ≤ W z)
    (hK : ∀ z, K z < Dim z ∨ K z = 0)
    (hprefix : ∀ z, K z ≤ firstDependentRow (B z) (Dim z)) :
    WordFn W fun z => rowRelationNumerator (B z) (Dim z) (K z) (I z) := by
  let H z := rowRelationBorder (B z) (Dim z) (K z) (I z)
  have hn : UnaryFn fun z => Dim z + 1 := hd.add (UnaryFn.const 1)
  have hentry := rowRelationBorder_entry_wordFn hW.lift hd.lift hk.lift hi.lift
    (UnaryFn.index.div hn.lift) (UnaryFn.index.mod hn.lift)
    (mem_FP_comp pairFst_mem_FP hX) (fun y => hrep (pairFst y))
    (fun y => hK (pairFst y))
  have hbnd : ∀ z a, a < Dim z + 1 → ∀ b, b < Dim z + 1 →
      |H z a b| ≤ inverseEntryBound (Dim z) (2 ^ U z) := by
    intro z a ha b hb
    rcases hK z with hlt | hz
    · apply abs_rowRelationBorder_le (U := 2 ^ U z) _ hlt (I z) a ha b hb
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hB z
    · simp only [H, hz, rowRelationBorder, Nat.not_lt_zero, ite_false, and_false, abs_zero]
      positivity
  have hlead : ∀ z l, 1 ≤ l → l < K z → leadMinor (H z) l ≠ 0 := by
    intro z l _ hl
    rw [rowRelationBorder_leadMinor (B z) (Dim z) (K z) (I z) l (by omega)]
    exact firstDependentRow_prefix_ne_zero (B z) (Dim z)
      ((Nat.le_of_lt hl).trans (hprefix z))
  have hloop := bareissEntry_wordFn hW hn hk hk hk hentry
    (fun z => by rcases hK z with hlt | hz <;> omega) hbnd hlead
    (fun z => inverseWordWidth_elimination (hwidth z))
    (fun z => by rcases hK z with hlt | hz <;> omega)
    (fun z => by rcases hK z with hlt | hz <;> omega)
  have hborder : WordFn W fun z => leadMinor (H z) (K z + 1) :=
    hloop.of_eq fun z => by
      rw [(bareiss_int_eq_borderedMinor (H z) (K z) (hlead z)).1
        (K z) (K z) le_rfl le_rfl, borderedMinor_self]
  have hminorLoop := bareissEntry_wordFn hW hn (hk.sub (UnaryFn.const 1))
    (hk.sub (UnaryFn.const 1)) (hk.sub (UnaryFn.const 1)) hentry
    (fun z => by rcases hK z with hlt | hz <;> omega) hbnd
    (fun z l h1 hl => hlead z l h1 (by omega))
    (fun z => inverseWordWidth_elimination (hwidth z))
    (fun z => by rcases hK z with hlt | hz <;> omega)
    (fun z => by rcases hK z with hlt | hz <;> omega)
  have hminor : WordFn W fun z => leadMinor (gram (B z) (Dim z)) (K z) := by
    apply (WordFn.ite (FPPred.eq hk (UnaryFn.const 0))
      (WordFn.ofNat hW (UnaryFn.const 1)) hminorLoop).of_eq
    intro z
    split_ifs with hz
    · rw [hz, leadMinor_zero]
      rfl
    · rw [(bareiss_int_eq_borderedMinor (H z) (K z - 1)
        (fun l h1 hl => hlead z l h1 (by omega))).1 _ _ le_rfl le_rfl,
        borderedMinor_self]
      have hstep : K z - 1 + 1 = K z := by omega
      rw [hstep, rowRelationBorder_leadMinor _ _ _ _ _ le_rfl]
  exact (WordFn.ite (FPPred.lt hi hk) hborder
    (WordFn.ite (FPPred.eq hi hk) hminor (WordFn.zero hW))).of_eq fun _ => rfl

/-- The exact, deterministic normal numerator is a polynomial-time signed-word family. -/
theorem slabNormalNumerator_wordFn {W Dim U V I : List Bool → ℕ}
    {Scale : List Bool → ℤ} {B : List Bool → ℕ → ℕ → ℤ}
    {X : List Bool → List Bool}
    (hW : UnaryFn W) (hd : UnaryFn Dim) (hi : UnaryFn I)
    (hScale : WordFn W Scale) (hScaleBound : ∀ z, |Scale z| ≤ (2 : ℤ) ^ V z)
    (hX : X ∈ FP) (hrep : ∀ z, X z = matStr (W z) (B z) (Dim z) (Dim z))
    (hB : ∀ z a, a < Dim z → ∀ b, b < Dim z → |B z a b| ≤ (2 : ℤ) ^ U z)
    (hwidth : ∀ z, inverseWordWidth (Dim z) (U z) (V z) ≤ W z) :
    WordFn W fun z => slabNormalNumerator (B z) (Dim z) (Scale z) (I z) := by
  let K z := if firstDependentRow (B z) (Dim z) < Dim z then
    firstDependentRow (B z) (Dim z) else Dim z - 1
  have hk : UnaryFn K := safe_prefix_unary hW hd hX hrep hB hwidth
  have hK : ∀ z, K z < Dim z ∨ K z = 0 := by
    intro z
    dsimp only [K]
    split_ifs <;> omega
  have hprefix : ∀ z, K z ≤ firstDependentRow (B z) (Dim z) := by
    intro z
    have hle := firstDependentRow_le (B z) (Dim z)
    dsimp only [K]
    split_ifs <;> omega
  have hrelation := rowRelationNumerator_wordFn hW hd hk hi hX hrep hB hwidth hK hprefix
  have hrow := safeInverseRowSum_wordFn hW.lift hd.lift UnaryFn.index (hScale.comp pairFst_mem_FP)
    (fun y => hScaleBound (pairFst y)) (mem_FP_comp pairFst_mem_FP hX)
    (fun y => hrep (pairFst y)) (fun y => hB (pairFst y))
    (fun y => hwidth (pairFst y))
  have hargmax := UnaryFn.argmaxIdx (W := W) hd hrow (fun z i _ j _ => by
    have hleft := safeInverseRowSum_abs_le (hB z) (Scale z) (hScaleBound z) j
    have hright := safeInverseRowSum_abs_le (hB z) (Scale z) (hScaleBound z) i
    apply fits_of_abs_le_two_pow (E := V z + 2 * Dim z + inverseMinorExp (Dim z) (U z) +
      U z + 1)
    · calc
        |safeInverseRowSum (B z) (Dim z) (Scale z) j -
            safeInverseRowSum (B z) (Dim z) (Scale z) i| ≤
            |safeInverseRowSum (B z) (Dim z) (Scale z) j| +
              |safeInverseRowSum (B z) (Dim z) (Scale z) i| := by
          simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le
            (safeInverseRowSum (B z) (Dim z) (Scale z) j) 0
            (safeInverseRowSum (B z) (Dim z) (Scale z) i)
        _ ≤ (2 : ℤ) ^ (V z + 2 * Dim z + inverseMinorExp (Dim z) (U z) + U z) +
            2 ^ (V z + 2 * Dim z + inverseMinorExp (Dim z) (U z) + U z) :=
          add_le_add hleft hright
        _ = _ := by rw [pow_succ]; ring
    · have hw := hwidth z
      unfold inverseWordWidth at hw
      omega)
  have hnum := safeInverseNum_wordFn hW hd hargmax hi hScale hX hrep hB hwidth
  have hregular := inverseNonsingular_fpPred hW hd hX hrep hB hwidth
  apply (WordFn.ite (FPPred.lt hi hd)
    (WordFn.ite hregular hnum hrelation) (WordFn.zero hW)).of_eq
  intro z
  by_cases hir : I z < Dim z
  · rw [ite_eq_left hir]
    by_cases hr : (Matrix.of fun a b : Fin (Dim z) => B z a b).det ≠ 0
    · rw [ite_eq_left hr]
      have hdpos : 0 < Dim z := by omega
      have hf : safeInverseRowSum (B z) (Dim z) (Scale z) =
          inverseRowSum (B z) (Dim z) (Scale z) := by
        funext j
        exact safeInverseRowSum_of_regular _ _ _ _ hr
      rw [hf, safeInverseNum_of_regular _ _ _ _ _ hr hir]
      simp only [slabNormalNumerator, ite_eq_left hir, ite_eq_right hr,
        firstMaxIndex_eq_argmaxIdx _ hdpos, Option.elim_some]
    · rw [ite_eq_right hr]
      have hdet : (Matrix.of fun a b : Fin (Dim z) => B z a b).det = 0 := not_ne_iff.mp hr
      have hfree := firstDependentRow_lt_of_det_eq_zero (by omega : 0 < Dim z) hdet
      simp only [slabNormalNumerator, ite_eq_left hir, ite_eq_left hdet, K,
        ite_eq_left hfree]
  · rw [ite_eq_right hir]
    simp only [slabNormalNumerator, ite_eq_right hir]

end LinearProgramming
