import SchubertSandwich.SchubertIntersections.BorelWord
import SchubertSandwich.FlagVarieties.Schubert.SignedSwap
import SchubertSandwich.FlagVarieties.TypeA.Permutations.WordRoots

/-! # Signed swaps and word-root positions

The signed permutation prefix records a unit weight on each column. Moving
each transvection past that prefix places it at the corresponding word root.
-/

noncomputable section

namespace SchubertIntersections

open Schubert.FinPermutation
open scoped Classical

variable {K : Type*} [Field K] {n : ℕ}

/-- Root positions obtained from the preceding permutation along an indexed word. -/
def wordRootPositions : {m : ℕ} → (Fin m → AdjacentPosition n) →
    Equiv.Perm (Fin n) → Fin m → Fin n × Fin n
  | 0, _, _ => fun i => Fin.elim0 i
  | m + 1, a, w => Fin.cons (w (a 0).left, w (a 0).right)
      (wordRootPositions (fun i : Fin m => a i.succ) (rightAdjacentSwap w (a 0)))

/-- Indexed root positions agree exactly with the list-based word-root producer. -/
theorem ofFn_wordRootPositions {m : ℕ} (a : Fin m → AdjacentPosition n)
    (w : Equiv.Perm (Fin n)) :
    List.ofFn (wordRootPositions a w) = wordRootsFrom w (List.ofFn a) := by
  induction m generalizing w with
  | zero => simp only [List.ofFn_zero, wordRootsFrom]
  | succ m ih =>
    simp only [List.ofFn_succ, wordRootPositions, Fin.cons_zero, Fin.cons_succ,
      wordRootsFrom, ih]

/-- Unit ratios of prefix column weights, in the original order of word positions. -/
def signedWordScales : {m : ℕ} → (Fin m → AdjacentPosition n) →
    Equiv.Perm (Fin n) → (Fin n → Kˣ) → Fin m → Kˣ
  | 0, _, _, _ => fun i => Fin.elim0 i
  | m + 1, a, w, d => Fin.cons (d (a 0).left * (d (a 0).right)⁻¹)
      (signedWordScales (fun i : Fin m => a i.succ)
        (rightAdjacentSwap w (a 0)) (signedNextWeights (a 0) d))

/-- Rescaling indexed parameters by their prefix unit weights is bijective. -/
theorem signedWordScales_bijective {m : ℕ} (a : Fin m → AdjacentPosition n)
    (w : Equiv.Perm (Fin n)) (d : Fin n → Kˣ) :
    Function.Bijective (fun t : Fin m → K =>
      fun i => (signedWordScales a w d i : K) * t i) := by
  constructor
  · intro s t heq
    funext i
    exact mul_left_cancel₀ (signedWordScales a w d i).ne_zero (congrFun heq i)
  · intro q
    refine ⟨fun i => (((signedWordScales a w d i)⁻¹ : Kˣ) : K) * q i, ?_⟩
    funext i
    change (signedWordScales a w d i : K) *
      ((((signedWordScales a w d i)⁻¹ : Kˣ) : K) * q i) = q i
    have hcancel : (signedWordScales a w d i : K) *
        (((signedWordScales a w d i)⁻¹ : Kˣ) : K) = 1 :=
      (signedWordScales a w d i).val_inv
    rw [← mul_assoc, hcancel, one_mul]

/-- A signed permutation prefix transports one adjacent affine representative to its root. -/
theorem monomialMatrix_simpleBruhat (w : Equiv.Perm (Fin n)) (d : Fin n → Kˣ)
    (a : AdjacentPosition n) (t : K) :
    monomialMatrix w d * simpleBruhatMatrix a t =
      Matrix.transvection (w a.left) (w a.right) (((d a.left * (d a.right)⁻¹ : Kˣ) : K) * t) *
        monomialMatrix (rightAdjacentSwap w a) (signedNextWeights a d) := by
  rw [simpleBruhat_eq_transvection, ← Matrix.mul_assoc, monomialMatrix_transvection,
    Matrix.mul_assoc, monomialMatrix_mul_signedSwap]

/-- Moving every signed swap right leaves the transvections at their prefix roots. -/
theorem monomial_word_transport {m : ℕ} (a : Fin m → AdjacentPosition n)
    (w : Equiv.Perm (Fin n)) (d : Fin n → Kˣ) (t : Fin m → K) :
    monomialMatrix w d * (simpleBruhatWord a t).val =
      (List.ofFn (fun i => Matrix.transvection (wordRootPositions a w i).1
        (wordRootPositions a w i).2 ((signedWordScales a w d i : K) * t i))).prod *
        (monomialMatrix w d * (simpleBruhatWord a (fun _ => (0 : K))).val) := by
  induction m generalizing w d with
  | zero => simp only [simpleBruhatWord_nil, Matrix.GeneralLinearGroup.coe_one,
      Matrix.mul_one, List.ofFn_zero, List.prod_nil, Matrix.one_mul]
  | succ m ih =>
    simp only [simpleBruhatWord_succ, Matrix.GeneralLinearGroup.coe_mul,
      coe_simpleBruhatUnit, List.ofFn_succ, List.prod_cons,
      wordRootPositions, signedWordScales, Fin.cons_zero, Fin.cons_succ]
    rw [← Matrix.mul_assoc, monomialMatrix_simpleBruhat, Matrix.mul_assoc,
      ih (fun i => a i.succ) (rightAdjacentSwap w (a 0)) (signedNextWeights (a 0) d)
        (fun i => t i.succ)]
    rw [← Matrix.mul_assoc (monomialMatrix w d) (simpleBruhatMatrix (a 0) (0 : K)),
      monomialMatrix_mul_signedSwap]
    simp only [Matrix.mul_assoc]

/-- An signed word is its ordered root product followed by its zero-parameter word. -/
theorem simpleBruhatWord_root_factor {m : ℕ} (a : Fin m → AdjacentPosition n)
    (t : Fin m → K) :
    (simpleBruhatWord a t).val =
      (List.ofFn (fun i => Matrix.transvection
        (wordRootPositions a (Equiv.refl _) i).1 (wordRootPositions a (Equiv.refl _) i).2
        ((signedWordScales a (Equiv.refl _) (fun _ => (1 : Kˣ)) i : K) * t i))).prod *
          (simpleBruhatWord a (fun _ => (0 : K))).val := by
  simpa only [monomialMatrix_one, Matrix.one_mul] using
    monomial_word_transport a (Equiv.refl _) (fun _ => (1 : Kˣ)) t

/-- The permutation and unit column weights after the complete zero-parameter signed word. -/
def signedWordEnd : {m : ℕ} → (Fin m → AdjacentPosition n) →
    Equiv.Perm (Fin n) → (Fin n → Kˣ) → Equiv.Perm (Fin n) × (Fin n → Kˣ)
  | 0, _, w, d => (w, d)
  | m + 1, a, w, d => signedWordEnd (fun i : Fin m => a i.succ)
      (rightAdjacentSwap w (a 0)) (signedNextWeights (a 0) d)

/-- The final recorded permutation is exactly the prescribed right-adjacent word product. -/
theorem signedWordEnd_permutation {m : ℕ} (a : Fin m → AdjacentPosition n)
    (w : Equiv.Perm (Fin n)) (d : Fin n → Kˣ) :
    (signedWordEnd a w d).1 = applyRightAdjacentWord (List.ofFn a) w := by
  induction m generalizing w d with
  | zero => rfl
  | succ m ih =>
    simp only [signedWordEnd, List.ofFn_succ, applyRightAdjacentWord_cons, ih]

/-- The zero-parameter word has precisely its recorded monomial matrix. -/
theorem monomial_zeroWord {m : ℕ} (a : Fin m → AdjacentPosition n)
    (w : Equiv.Perm (Fin n)) (d : Fin n → Kˣ) :
    monomialMatrix w d * (simpleBruhatWord a (fun _ => (0 : K))).val =
      monomialMatrix (signedWordEnd a w d).1 (signedWordEnd a w d).2 := by
  induction m generalizing w d with
  | zero => simp only [simpleBruhatWord_nil, Matrix.GeneralLinearGroup.coe_one,
      Matrix.mul_one, signedWordEnd]
  | succ m ih =>
    simp only [simpleBruhatWord_succ, Matrix.GeneralLinearGroup.coe_mul,
      coe_simpleBruhatUnit, signedWordEnd]
    rw [← Matrix.mul_assoc, monomialMatrix_mul_signedSwap, ih]

/-- The zero signed word is an ordinary permutation frame times an invertible diagonal. -/
theorem simpleBruhatWord_zero_diagonal {m : ℕ} (a : Fin m → AdjacentPosition n) :
    (simpleBruhatWord a (fun _ => (0 : K))).val =
      ((applyRightAdjacentWord (List.ofFn a) (Equiv.refl (Fin n))).symm.toPEquiv.toMatrix :
        Matrix (Fin n) (Fin n) K) *
          Matrix.diagonal
            (fun j => ((signedWordEnd a (Equiv.refl _) (fun _ => (1 : Kˣ))).2 j : K)) := by
  have h := monomial_zeroWord a (Equiv.refl _) (fun _ => (1 : Kˣ))
  rw [monomialMatrix_one, Matrix.one_mul, monomialMatrix_eq_perm_diagonal,
    signedWordEnd_permutation] at h
  exact h

end SchubertIntersections
