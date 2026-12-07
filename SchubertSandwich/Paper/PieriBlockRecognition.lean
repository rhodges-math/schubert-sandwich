import SchubertSandwich.Paper.PieriBlockProducts
import SchubertSandwich.Paper.InputWordData

/-! # Polynomial-time recognition of separated three-position rotations -/

namespace Sandwich

open Complexity

private def PieriBlockPatternAt (values : ℕ → ℕ) (i : ℕ) : Prop :=
  values i = i + 1 ∧ values (i + 1) = i + 2 ∧ values (i + 2) = i

/-- Every moved position belongs to an observed contiguous column rotation. -/
def PieriProductCheck (n : ℕ) (values : ℕ → ℕ) : Prop :=
  ∀ i < n, values i = i ∨ ∃ k < n - 2, PieriBlockPatternAt values k ∧ k ≤ i ∧ i < k + 3

/-- The local one-line test recognizes exactly the separated column products. -/
theorem pieriProductCheck_iff {n : ℕ} (v : Equiv.Perm (Fin n)) (values : ℕ → ℕ)
    (h : ∀ i : Fin n, values i.val = (v i).val) :
    PieriProductCheck n values ↔ IsSeparatedPieriProduct v := by
  have hr (k : Fin (n - 2)) : PieriBlockPatternAt values k.val ↔ IsPieriBlockPattern v k := by
    have h₀ := h (pieriBlockPosition k 0)
    have h₁ := h (pieriBlockPosition k 1)
    have h₂ := h (pieriBlockPosition k 2)
    change values k.val = _ at h₀
    change values (k.val + 1) = _ at h₁
    change values (k.val + 2) = _ at h₂
    simp only [PieriBlockPatternAt, h₀, h₁, h₂, IsPieriBlockPattern]
  rw [separatedPieriProduct_iff_local]
  constructor
  · intro htest i
    rcases htest i.val i.isLt with hi | ⟨k, hk, hp, hi⟩
    · exact Or.inl (Fin.ext ((h i).symm.trans hi))
    · exact Or.inr ⟨⟨k, hk⟩, (hr ⟨k, hk⟩).mp hp, hi⟩
  · intro htest i hi
    let index : Fin n := ⟨i, hi⟩
    rcases htest index with he | ⟨k, hp, hblock⟩
    · exact Or.inl ((h index).trans (congrArg Fin.val he))
    · exact Or.inr ⟨k.val, k.isLt, (hr k).mpr hp, hblock⟩

private theorem applyIndexed_unary {V : List Bool → ℕ → ℕ}
    (hv : UnaryFn (fun q => V (pairFst q) (pairSnd q).length))
    {F : List Bool → List Bool} {I : List Bool → ℕ} (hF : F ∈ FP) (hi : UnaryFn I) :
    UnaryFn (fun z => V (F z) (I z)) := by
  refine (hv.comp (mem_FP_pair hF hi.mem_FP)).of_eq fun z => ?_
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

private theorem pieriBlockPatternAt_fp {V : List Bool → ℕ → ℕ}
    (hv : UnaryFn (fun q => V (pairFst q) (pairSnd q).length))
    {F : List Bool → List Bool} {K : List Bool → ℕ} (hF : F ∈ FP) (hk : UnaryFn K) :
    FPPred (fun z => PieriBlockPatternAt (V (F z)) (K z)) :=
  let hk₁ := hk.add (UnaryFn.const 1)
  let hk₂ := hk.add (UnaryFn.const 2)
  (FPPred.eq (applyIndexed_unary hv hF hk) hk₁).and
    ((FPPred.eq (applyIndexed_unary hv hF hk₁) hk₂).and
      (FPPred.eq (applyIndexed_unary hv hF hk₂) hk))

/-- Bounded variable access gives a polynomial-time test for the column factors. -/
theorem pieriProductCheck_fp {N : List Bool → ℕ} {V : List Bool → ℕ → ℕ}
    (hn : UnaryFn N) (hv : UnaryFn (fun q => V (pairFst q) (pairSnd q).length)) :
    FPPred (fun z => PieriProductCheck (N z) (V z)) := by
  have hsame := FPPred.eq hv UnaryFn.index
  have hctx := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hi := UnaryFn.index.comp pairFst_mem_FP
  have hk := UnaryFn.index
  have hlocal := (pieriBlockPatternAt_fp hv hctx hk).and
    ((FPPred.le hk hi).and (FPPred.lt hi (hk.add (UnaryFn.const 3))))
  have hmatch := FPPred.exists_lt ((hn.comp pairFst_mem_FP).sub (UnaryFn.const 2)) hlocal
  refine (FPPred.forall_lt hn (hsame.or hmatch)).of_iff fun z => ?_
  simp only [PieriProductCheck, Function.comp_apply, pairFst_pair, pairSnd_pair,
    List.length_replicate]

end Sandwich
