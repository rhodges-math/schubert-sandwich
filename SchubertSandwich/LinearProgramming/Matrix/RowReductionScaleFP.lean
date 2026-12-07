import SchubertSandwich.LinearProgramming.Matrix.RowReductionFP
import SchubertSandwich.LinearProgramming.Matrix.RowReductionNumerators

/-!
# Polynomial-time normalization denominator

A bounded absolute maximum of the deterministic integer row supplies the exact common
normalization denominator. The empty matrix has denominator zero; positive dimensions
retain the positive denominator of the rational normal representation.
-/

open Complexity Matrix

namespace LinearProgramming

/-- The largest absolute numerator is the value at the bounded first maximum. -/
theorem slabNormalScale_eq_abs_argmax (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ) (hd : 0 < d) :
    slabNormalScale B d D =
      |slabNormalNumerator B d D (argmaxIdx (fun i => |slabNormalNumerator B d D i|) d)| := by
  let j := argmaxIdx (fun i => |slabNormalNumerator B d D i|) d
  have hj : j < d := argmaxIdx_lt _ hd
  apply le_antisymm
  · have hsup : ((Finset.univ : Finset (Fin d)).sup
        (fun i => (slabNormalNumerator B d D i).natAbs)) ≤
          (slabNormalNumerator B d D j).natAbs := by
      apply Finset.sup_le
      intro i _
      have hmax := le_argmaxIdx (fun i => |slabNormalNumerator B d D i|) i.isLt
      apply Int.ofNat_le.mp
      simpa only [Int.natCast_natAbs, j] using hmax
    have hcast : ((((Finset.univ : Finset (Fin d)).sup
        (fun i => (slabNormalNumerator B d D i).natAbs) : ℕ) : ℤ)) ≤
          ((slabNormalNumerator B d D j).natAbs : ℤ) := by exact_mod_cast hsup
    simpa only [slabNormalScale, j, Int.natCast_natAbs] using hcast
  · exact abs_slabNormalNumerator_le_scale B d D ⟨j, hj⟩

/-- The exact common normalization denominator is polynomial-time at the inverse width. -/
theorem slabNormalScale_wordFn {W Dim U V : List Bool → ℕ}
    {Scale : List Bool → ℤ} {B : List Bool → ℕ → ℕ → ℤ}
    {X : List Bool → List Bool}
    (hW : UnaryFn W) (hd : UnaryFn Dim)
    (hScale : WordFn W Scale) (hScaleBound : ∀ z, |Scale z| ≤ (2 : ℤ) ^ V z)
    (hX : X ∈ FP) (hrep : ∀ z, X z = matStr (W z) (B z) (Dim z) (Dim z))
    (hB : ∀ z a, a < Dim z → ∀ b, b < Dim z → |B z a b| ≤ (2 : ℤ) ^ U z)
    (hwidth : ∀ z, inverseWordWidth (Dim z) (U z) (V z) ≤ W z) :
    WordFn W fun z => slabNormalScale (B z) (Dim z) (Scale z) := by
  have hnum := slabNormalNumerator_wordFn hW.lift hd.lift UnaryFn.index
    (hScale.comp pairFst_mem_FP) (fun y => hScaleBound (pairFst y))
    (mem_FP_comp pairFst_mem_FP hX) (fun y => hrep (pairFst y))
    (fun y => hB (pairFst y)) (fun y => hwidth (pairFst y))
  have habs := hnum.abs (fun y => slabNormalNumerator_fits (hB (pairFst y))
    (Scale (pairFst y)) (hScaleBound (pairFst y)) (hwidth (pairFst y)) (pairSnd y).length)
  have hargmax := UnaryFn.argmaxIdx (W := W) hd habs (fun z i _ j _ => by
    have hi := slabNormalNumerator_abs_le (hB z) (Scale z) (hScaleBound z) i
    have hj := slabNormalNumerator_abs_le (hB z) (Scale z) (hScaleBound z) j
    apply fits_of_abs_le_two_pow
      (E := V z + Dim z + inverseMinorExp (Dim z) (U z) + U z + 1)
    · calc
        abs (abs (slabNormalNumerator (B z) (Dim z) (Scale z) j) -
            abs (slabNormalNumerator (B z) (Dim z) (Scale z) i)) ≤
          |slabNormalNumerator (B z) (Dim z) (Scale z) j| +
            |slabNormalNumerator (B z) (Dim z) (Scale z) i| := by
          simpa only [sub_zero, zero_sub, abs_neg, abs_abs] using abs_sub_le
            |slabNormalNumerator (B z) (Dim z) (Scale z) j| 0
            |slabNormalNumerator (B z) (Dim z) (Scale z) i|
        _ ≤ (2 : ℤ) ^ (V z + Dim z + inverseMinorExp (Dim z) (U z) + U z) +
            2 ^ (V z + Dim z + inverseMinorExp (Dim z) (U z) + U z) := add_le_add hj hi
        _ = _ := by rw [pow_succ]; ring
    · have hw := hwidth z
      unfold inverseWordWidth at hw
      omega)
  have hselected := slabNormalNumerator_wordFn hW hd hargmax hScale hScaleBound
    hX hrep hB hwidth
  have hselectedAbs := hselected.abs (fun z => slabNormalNumerator_fits (hB z)
    (Scale z) (hScaleBound z) (hwidth z) _)
  apply (WordFn.ite (FPPred.eq hd (UnaryFn.const 0)) (WordFn.zero hW) hselectedAbs).of_eq
  intro z
  split_ifs with hz
  · have hzero : (0 : ℤ) = slabNormalScale (B z) 0 (Scale z) := by
      simp only [slabNormalScale, Finset.univ_eq_empty, Finset.sup_empty]
      rfl
    simpa only [hz] using hzero
  · exact (slabNormalScale_eq_abs_argmax _ _ _ (by omega)).symm

end LinearProgramming
