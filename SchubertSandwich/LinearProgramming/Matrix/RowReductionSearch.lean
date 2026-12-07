import SchubertSandwich.LinearProgramming.Matrix.RowReductionWidth
import SchubertSandwich.LinearProgramming.Vectors.Search

/-!
# Bounded searches for the deterministic row

The first zero Gram pivot is detected by a bounded search. Pivot correctness is needed
only through the first zero, where every preceding Gram prefix is nonsingular.
-/

open Complexity Matrix

namespace LinearProgramming

/-- The first zero pivot word, with the dimension as sentinel when every pivot is nonzero. -/
def firstZeroGramPivot (W d : ℕ) (X : List Bool) : ℕ :=
  firstIdx (fun k => inversePivotStr W d X k = word W 0) d

/-- Searching the pivot words is polynomial-time on every input string. -/
theorem firstZeroGramPivot_unary {W Dim : List Bool → ℕ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hd : UnaryFn Dim) (hX : X ∈ FP) :
    UnaryFn fun z => firstZeroGramPivot (W z) (Dim z) (X z) := by
  unfold firstZeroGramPivot
  apply UnaryFn.firstIdx_of_iff hd
    (FPPred.eqString
      (inversePivotStr_mem_FP hW.lift hd.lift UnaryFn.index
        (mem_FP_comp pairFst_mem_FP hX))
      (WordFn.zero hW.lift).mem_FP)
  intro z j _
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- The first zero raw pivot is exactly the first dependent row of the original matrix. -/
theorem firstZeroGramPivot_matStr_eq {B : ℕ → ℕ → ℤ} {d u v W : ℕ}
    (hB : ∀ a < d, ∀ b < d, |B a b| ≤ (2 : ℤ) ^ u)
    (hW : inverseWordWidth d u v ≤ W) :
    firstZeroGramPivot W d (matStr W (fun a b => B b a) d d) = firstDependentRow B d := by
  let T := fun a b => B b a
  let X := matStr W T d d
  let E := inverseEntryBound d (2 ^ u)
  let k := firstDependentRow B d
  let s := firstZeroGramPivot W d X
  have htranspose : ∀ a < d, ∀ b < d, |T a b| ≤ ((2 ^ u : ℕ) : ℤ) := by
    intro a ha b hb
    exact_mod_cast hB b hb a ha
  have hH := abs_inverseBorder_le htranspose 0 0
  have hwidth := inverseWordWidth_elimination hW
  have hgram : inverseGram T d = gram B d := rfl
  have hminor (j : ℕ) (hj : j < d) :
      |leadMinor (gram B d) (j + 1)| ≤ (inverseMinorBound d (2 ^ u) : ℤ) := by
    have hb := abs_leadMinor_le_minorBound (by omega : j + 1 ≤ d + 1) hH
    rw [inverseBorder_leadMinor T d 0 0 (j + 1) (by omega), hgram] at hb
    exact hb
  have hfits (j : ℕ) (hj : j < d) : Fits W (leadMinor (gram B d) (j + 1)) := by
    have hone : (1 : ℤ) ≤ inverseMinorBound d (2 ^ u) := by
      exact_mod_cast one_le_minorBound (d + 1) E
    have hsquare : (inverseMinorBound d (2 ^ u) : ℤ) ≤
        (inverseMinorBound d (2 ^ u) : ℤ) ^ 2 := by nlinarith
    exact (hminor j hj).trans_lt (hsquare.trans_lt hwidth)
  have hread (j : ℕ) (hj : j < d) (hjk : j ≤ k) :
      inversePivotStr W d X j = word W (leadMinor (gram B d) (j + 1)) := by
    have hp := inversePivotStr_matStr W d E T hj hH (fun l _ hlj => by
      rw [hgram]
      exact firstDependentRow_prefix_ne_zero B d (by omega)) hwidth
    simpa only [hgram] using hp
  have hzero (j : ℕ) (hj : j < d) (hjk : j ≤ k) :
      inversePivotStr W d X j = word W 0 ↔ leadMinor (gram B d) (j + 1) = 0 := by
    rw [hread j hj hjk]
    constructor
    · intro heq
      have hdecode := congrArg wordInt heq
      simpa only [wordInt_word (hfits j hj), wordInt_word (fits_zero W)] using hdecode
    · intro heq
      rw [heq]
  have hkd : k ≤ d := firstDependentRow_le B d
  have hsk : k ≤ s := by
    by_contra hlt
    have hlt' : s < k := by omega
    have hsd : s < d := by omega
    have hspec : inversePivotStr W d X s = word W 0 :=
      firstIdx_spec (p := fun j => inversePivotStr W d X j = word W 0) hsd
    exact firstDependentRow_prefix_ne_zero B d (by omega : s + 1 ≤ k)
      ((hzero s hsd hlt'.le).mp hspec)
  have hks : s ≤ k := by
    by_cases hk : k < d
    · have hnonempty : (dependentRowPrefixes B d).Nonempty := by
        by_contra hempty
        have heq : firstDependentRow B d = d := by
          simp only [firstDependentRow, dite_eq_right hempty]
        omega
      have hnext := (mem_dependentRowPrefixes.mp (firstDependentRow_mem hnonempty)).2
      have hp : inversePivotStr W d X k = word W 0 := (hzero k hk le_rfl).mpr hnext
      by_contra hlt
      have hks' : k < s := by omega
      exact not_of_lt_firstIdx
        (p := fun j => inversePivotStr W d X j = word W 0) hks' hp
    · have hs : s ≤ d := firstIdx_le
      omega
  exact le_antisymm hks hsk

/-- The finite first-maximum rule is exactly the existing bounded integer argmax search. -/
theorem firstMaxIndex_eq_argmaxIdx (f : ℕ → ℤ) {d : ℕ} (hd : 0 < d) :
    firstMaxIndex (fun i : Fin d => f i) = some ⟨argmaxIdx f d, argmaxIdx_lt f hd⟩ := by
  obtain ⟨i, hi⟩ := exists_firstMaxIndex (fun i : Fin d => f i) hd
  have hmax : ∀ j < d, f j ≤ f i := fun j hj => firstMaxIndex_max hi ⟨j, hj⟩
  have hlo : argmaxIdx f d ≤ i.val := by
    by_contra hlt
    have hlt' : i.val < argmaxIdx f d := by omega
    exact not_of_lt_firstIdx (p := fun j => ∀ k < d, f k ≤ f j) hlt' hmax
  have hhi : i.val ≤ argmaxIdx f d :=
    firstMaxIndex_le hi ⟨argmaxIdx f d, argmaxIdx_lt f hd⟩
      (fun j => le_argmaxIdx f j.isLt)
  have heq : i = ⟨argmaxIdx f d, argmaxIdx_lt f hd⟩ := Fin.ext (le_antisymm hhi hlo)
  simpa only [heq] using hi

end LinearProgramming
