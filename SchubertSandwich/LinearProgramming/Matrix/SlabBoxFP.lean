import SchubertSandwich.LinearProgramming.Vectors.Loop
import SchubertSandwich.LinearProgramming.Words.Bounds
import Complexitylib.Classes.P.BoundedQuant
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Cleared integer comparisons for a box intersected with a slab -/

namespace LinearProgramming

open Complexity

/-- The integer scalar product over the coordinate range. -/
def slabDot (d : ℕ) (L X : ℕ → ℤ) : ℤ := ∑ i ∈ Finset.range d, L i * X i

/-- The sum of absolute values of integer coordinates. -/
def slabOneNorm (d : ℕ) (L : ℕ → ℤ) : ℤ := ∑ i ∈ Finset.range d, |L i|

/-- The cleared box and slab inequalities for the normal numerator `L`.
Here `D` is the positive common coefficient denominator and `K` is the box scale. -/
def slabBoxTest (d : ℕ) (D K R E : ℤ) (B : ℕ → ℕ → ℤ) (L X : ℕ → ℤ) : Prop :=
  (∀ i < d, |X i| ≤ K * R + E) ∧
    D * |slabDot d L X| ≤
      R * slabOneNorm d (fun j => slabDot d L (fun i => B i j)) + E * D * slabOneNorm d L

/-- A sum of bounded integer terms costs at most the coordinate count in extra bits. -/
theorem abs_sum_range_le_two_pow {f : ℕ → ℤ} {d a : ℕ}
    (h : ∀ i < d, |f i| ≤ (2 : ℤ) ^ a) :
    |∑ i ∈ Finset.range d, f i| ≤ (2 : ℤ) ^ (d + a) := by
  calc
    _ ≤ ∑ i ∈ Finset.range d, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range d, (2 : ℤ) ^ a :=
      Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi)
    _ = (d : ℤ) * (2 : ℤ) ^ a := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (2 : ℤ) ^ (d + a) := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast d.lt_two_pow_self.le) (by positivity)

private theorem slabDot_abs_le {d a : ℕ} {L X : ℕ → ℤ}
    (hL : ∀ i, |L i| ≤ (2 : ℤ) ^ a) (hX : ∀ i, |X i| ≤ (2 : ℤ) ^ a) :
    |slabDot d L X| ≤ (2 : ℤ) ^ (d + (a + a)) :=
  abs_sum_range_le_two_pow fun i _ => abs_mul_le_two_pow (hL i) (hX i)

private theorem slabOneNorm_abs_le {d a : ℕ} {L : ℕ → ℤ}
    (hL : ∀ i, |L i| ≤ (2 : ℤ) ^ a) :
    |slabOneNorm d L| ≤ (2 : ℤ) ^ (d + a) :=
  abs_sum_range_le_two_pow fun i _ => abs_abs_le_two_pow (hL i)

private theorem slabDot_wordFn {W N : List Bool → ℕ} (hW : UnaryFn W) (hN : UnaryFn N)
    {L X : List Bool → ℕ → ℤ}
    (hL : WordFn (fun y => W (pairFst y)) fun y => L (pairFst y) (pairSnd y).length)
    (hX : WordFn (fun y => W (pairFst y)) fun y => X (pairFst y) (pairSnd y).length) :
    WordFn W fun z => slabDot (N z) (L z) (X z) := WordFn.sum hW hN (hL.mul hX)

/-- Both comparisons are polynomial-time at a width covering the input magnitudes and sums. -/
theorem slabBoxTest_fpPred {W N A : List Bool → ℕ}
    {D K R E : List Bool → ℤ} {B : List Bool → ℕ → ℕ → ℤ}
    {L X : List Bool → ℕ → ℤ}
    (hW : UnaryFn W) (hN : UnaryFn N)
    (hD : WordFn W D) (hK : WordFn W K) (hR : WordFn W R) (hE : WordFn W E)
    (hB : WordFn (fun y => W (pairFst (pairFst y))) fun y =>
      B (pairFst (pairFst y)) (pairSnd y).length (pairSnd (pairFst y)).length)
    (hL : WordFn (fun y => W (pairFst y)) fun y => L (pairFst y) (pairSnd y).length)
    (hX : WordFn (fun y => W (pairFst y)) fun y => X (pairFst y) (pairSnd y).length)
    (bD : ∀ z, |D z| ≤ (2 : ℤ) ^ A z) (bK : ∀ z, |K z| ≤ (2 : ℤ) ^ A z)
    (bR : ∀ z, |R z| ≤ (2 : ℤ) ^ A z) (bE : ∀ z, |E z| ≤ (2 : ℤ) ^ A z)
    (bB : ∀ z i j, |B z i j| ≤ (2 : ℤ) ^ A z)
    (bL : ∀ z i, |L z i| ≤ (2 : ℤ) ^ A z) (bX : ∀ z i, |X z i| ≤ (2 : ℤ) ^ A z)
    (hwidth : ∀ z, 12 * (N z + A z + 1) ≤ W z) :
    FPPred fun z => slabBoxTest (N z) (D z) (K z) (R z) (E z) (B z) (L z) (X z) := by
  have hboxWord := ((hK.mul hR).add hE).comp pairFst_mem_FP
  have hXabs := hX.abs fun y =>
    fits_of_abs_le_two_pow (bX _ _) (by have h := hwidth (pairFst y); omega)
  have hbox := FPPred.forall_lt hN (FPPred.le_of_wordFn hXabs hboxWord fun y => by
    apply fits_of_abs_le_two_pow (abs_sub_le_two_pow (abs_abs_le_two_pow (bX _ _))
      (abs_add_le_two_pow (abs_mul_le_two_pow (bK _) (bR _)) (bE _)))
    have h := hwidth (pairFst y)
    omega)
  have hLnorm : WordFn W (fun z => slabOneNorm (N z) (L z)) :=
    WordFn.sum hW hN (hL.abs fun y =>
      fits_of_abs_le_two_pow (bL _ _) (by have h := hwidth (pairFst y); omega))
  have hLdot := slabDot_wordFn hW hN hL hX
  have hLB := slabDot_wordFn (L := fun y i => L (pairFst y) i)
    (X := fun y i => B (pairFst y) i (pairSnd y).length)
    (hW.comp pairFst_mem_FP) (hN.comp pairFst_mem_FP)
    (hL.atIndex (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) UnaryFn.idx) hB
  have hLBnorm : WordFn W (fun z =>
      slabOneNorm (N z) (fun j => slabDot (N z) (L z) (fun i => B z i j))) :=
    WordFn.sum hW hN (hLB.abs fun y => fits_of_abs_le_two_pow
      (slabDot_abs_le (bL _) (fun i => bB _ i (pairSnd y).length))
      (by have h := hwidth (pairFst y); omega))
  have hleft := hD.mul (hLdot.abs fun z =>
    fits_of_abs_le_two_pow (slabDot_abs_le (bL z) (bX z)) (by have h := hwidth z; omega))
  have hright := (hR.mul hLBnorm).add ((hE.mul hD).mul hLnorm)
  have hslab := FPPred.le_of_wordFn hleft hright fun z => by
    have hleft' := abs_mul_le_two_pow (bD z)
      (abs_abs_le_two_pow (slabDot_abs_le (d := N z) (bL z) (bX z)))
    have hLB' := slabOneNorm_abs_le (d := N z) fun j =>
      slabDot_abs_le (d := N z) (bL z) (fun i => bB z i j)
    have hright' := abs_add_le_two_pow (abs_mul_le_two_pow (bR z) hLB')
      (abs_mul_le_two_pow (abs_mul_le_two_pow (bE z) (bD z))
        (slabOneNorm_abs_le (d := N z) (bL z)))
    apply fits_of_abs_le_two_pow (abs_sub_le_two_pow hleft' hright')
    have h := hwidth z
    omega
  simpa only [slabBoxTest, pairFst_pair, pairSnd_pair, List.length_replicate] using hbox.and hslab

end LinearProgramming
